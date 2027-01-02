import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import {
  CHUNK_BYTES,
  DEVNET_PROGRAMS,
  ProofRejectedError,
  RECORD_BYTES,
  RECORD_SEED,
  UploadError,
  UploadIntegrityError,
  callerCheckInstruction,
  createAccountWithSeedInstruction,
  createSolmathStark,
  createKeypairFeeSponsor,
  createKitRpc,
  createMemorySessionStore,
  deriveCreateWithSeedAddress,
  generateTestSigner,
} from '../dist/index.js';

const EXTERNAL_RPC_URL = process.env.TEST_RPC_URL || '';
const ELF_DIR = process.env.STARK_ELF_DIR || '/tmp/solmath-stark-elfs';
const HAS_ELFS =
  Boolean(EXTERNAL_RPC_URL) ||
  (fs.existsSync(path.join(ELF_DIR, 'solmath_stark_verifier.so')) &&
    fs.existsSync(path.join(ELF_DIR, 'solmath_stark_example_caller.so')) &&
    fs.existsSync(path.join(ELF_DIR, 'aspis_upload.so')));

const RPC_PORT = Number(process.env.TEST_RPC_PORT || 18999);
const FAUCET_PORT = Number(process.env.TEST_FAUCET_PORT || 19901);
const RPC_URL = EXTERNAL_RPC_URL || `http://127.0.0.1:${RPC_PORT}`;

async function rpcJson(method, params = []) {
  const res = await fetch(RPC_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }),
  });
  const body = await res.json();
  if (body.error) throw new Error(`${method}: ${JSON.stringify(body.error)}`);
  return body.result;
}

async function airdropAndConfirm(address, lamports = 20_000_000_000) {
  const sig = await rpcJson('requestAirdrop', [address, lamports]);
  for (let i = 0; i < 60; i++) {
    const st = await rpcJson('getSignatureStatuses', [[sig]]);
    if (st?.value?.[0]?.confirmationStatus === 'confirmed' || st?.value?.[0]?.confirmationStatus === 'finalized') {
      return;
    }
    await new Promise((r) => setTimeout(r, 200));
  }
  throw new Error('Airdrop timed out');
}

async function startValidator() {
  const ledgerDir = fs.mkdtempSync(path.join(os.tmpdir(), 'solmath-stark-val-'));
  const args = [
    '--ledger',
    ledgerDir,
    '--reset',
    '--quiet',
    '--rpc-port',
    String(RPC_PORT),
    '--faucet-port',
    String(FAUCET_PORT),
    '--upgradeable-program',
    DEVNET_PROGRAMS.verifier,
    path.join(ELF_DIR, 'solmath_stark_verifier.so'),
    'none',
    '--upgradeable-program',
    DEVNET_PROGRAMS.caller,
    path.join(ELF_DIR, 'solmath_stark_example_caller.so'),
    'none',
    '--upgradeable-program',
    DEVNET_PROGRAMS.upload,
    path.join(ELF_DIR, 'aspis_upload.so'),
    'none',
  ];
  const proc = spawn('solana-test-validator', args, { stdio: ['ignore', 'pipe', 'pipe'] });
  let stderr = '';
  proc.stderr.on('data', (d) => {
    stderr += d.toString();
  });

  const deadline = Date.now() + 20_000;
  let healthy = false;
  while (Date.now() < deadline) {
    try {
      const res = await fetch(RPC_URL, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getHealth' }),
      });
      const j = await res.json();
      if (j.result === 'ok') {
        healthy = true;
        break;
      }
    } catch {
      // Validator still booting.
    }
    await new Promise((r) => setTimeout(r, 300));
  }
  if (!healthy) {
    proc.kill('SIGKILL');
    fs.rmSync(ledgerDir, { recursive: true, force: true });
    throw new Error(`solana-test-validator did not become healthy: ${stderr}`);
  }
  return {
    stop() {
      proc.kill('SIGTERM');
      setTimeout(() => {
        if (!proc.killed) proc.kill('SIGKILL');
      }, 2000).unref();
      fs.rmSync(ledgerDir, { recursive: true, force: true });
    },
  };
}

test(
  'Local validator end-to-end suite (fib, chain, dropped retry, reload-resume, tamper, wrong public input)',
  { skip: !HAS_ELFS && `Missing ELFs in ${ELF_DIR}` },
  async (t) => {
    const val = EXTERNAL_RPC_URL ? { stop() {} } : await startValidator();
    const stark = createSolmathStark({
      rpc: RPC_URL,
      cluster: 'localnet',
      programs: DEVNET_PROGRAMS,
      concurrency: 8,
    });

    try {
      const signer = await generateTestSigner();
      await airdropAndConfirm(signer.address);

      const fibDesc = await stark.demo.circuit('fib', 10, 13, 21);
      const chainDesc = await stark.demo.circuit('chain', 10, 13, 21);

      // 1. Register circuits (and verify idempotency).
      const regFib = await stark.registerCircuit(fibDesc, signer);
      assert.equal(regFib.alreadyRegistered, false);
      assert.equal(regFib.walletPrompts, 1);
      const regFibAgain = await stark.registerCircuit(fibDesc, signer);
      assert.equal(regFibAgain.alreadyRegistered, true);
      assert.equal(regFibAgain.signatures.length, 0);
      assert.equal(regFibAgain.walletPrompts, 0);

      const regChain = await stark.registerCircuit(chainDesc, signer);
      assert.equal(regChain.alreadyRegistered, false);
      assert.equal(regChain.walletPrompts, 1);

      // 2. Default session-key flow on a SINGLE-SIGN wallet (supportsBatchSign: false):
      //    exactly 1 wallet approval, user record account anchored to user wallet, 0 lamports left in session!
      const rawSingleUser = await generateTestSigner({ supportsBatchSign: false });
      await airdropAndConfirm(rawSingleUser.address);
      let singleSignCalls = 0;
      const singleSignUser = {
        ...rawSingleUser,
        async signTransaction(tx) {
          singleSignCalls++;
          return rawSingleUser.signTransaction(tx);
        },
      };
      const fibWit = await stark.demo.fibWitness(10, 2, 3);
      const fibRes = await stark.proveAndVerify({
        circuit: fibDesc,
        inputs: fibWit.trace,
        publicInputs: fibWit.publicInputs,
        signer: singleSignUser,
        seed: new Uint8Array(32).fill(7),
        pollIntervalMs: 150,
      });
      assert.equal(fibRes.verified, true);
      assert.equal(fibRes.signingMode, 'session');
      assert.equal(fibRes.counts.walletPrompts, 1);
      assert.equal(singleSignCalls, 1, 'single-sign wallet must be prompted exactly once');
      assert.equal(fibRes.counts.writeChunks, 62);
      assert.equal(fibRes.returnData.magic, 'ASTKRES1');
      assert.equal(fibRes.returnData.verdict, 1);
      assert.ok(fibRes.sessionAddress);
      assert.ok(fibRes.signatures.fund);
      assert.ok(fibRes.signatures.sweep);
      assert.ok(fibRes.rentRefundedLamports > 400_000_000n);
      assert.ok((fibRes.sessionSweptLamports ?? 0n) > 400_000_000n);
      // Record account is anchored to the USER wallet (not the ephemeral session key).
      const expectedUserRecord = await deriveCreateWithSeedAddress(
        singleSignUser.address,
        RECORD_SEED,
        DEVNET_PROGRAMS.caller,
      );
      assert.equal(fibRes.recordAccount, expectedUserRecord);
      // Staging account is closed and session account has EXACTLY 0 lamports left.
      assert.equal(await stark.rpc.getAccountInfo(fibRes.proofAccount), null);
      assert.equal(await stark.rpc.getBalance(fibRes.sessionAddress), 0n);
      console.log(
        'E2E_SESSION_FIB_N10',
        JSON.stringify({
          timings: fibRes.timings,
          counts: fibRes.counts,
          cu: Number(fibRes.computeUnits ?? 0n),
          sessionRemaining: 0,
        }),
      );

      // 3. Full proveAndVerify: Poseidon2 chain n=10 (session mode default, SOURCE_INLINE default).
      const chainInit = Uint32Array.from({ length: 24 }, (_, i) => 1000 + 17 * i);
      const chainWit = await stark.demo.chainWitness(10, chainInit);
      const chainRes = await stark.proveAndVerify({
        circuit: chainDesc,
        inputs: chainWit.trace,
        publicInputs: chainWit.publicInputs,
        signer: singleSignUser,
        seed: new Uint8Array(32).fill(7),
        pollIntervalMs: 150,
      });
      assert.equal(chainRes.verified, true);
      assert.equal(chainRes.signingMode, 'session');
      assert.equal(chainRes.counts.walletPrompts, 1);
      assert.equal(singleSignCalls, 2);
      assert.equal(chainRes.counts.writeChunks, 76);
      assert.equal(chainRes.returnData.magic, 'ASTKRES1');
      assert.ok(chainRes.rentRefundedLamports > 500_000_000n);
      assert.equal(await stark.rpc.getAccountInfo(chainRes.proofAccount), null);
      assert.equal(await stark.rpc.getBalance(chainRes.sessionAddress), 0n);
      console.log('E2E_CHAIN_N10', JSON.stringify({ timings: chainRes.timings, counts: chainRes.counts, cu: Number(chainRes.computeUnits ?? 0n) }));

      // 3b. Explicit wallet-batch mode option still works with 1 prompt on batch-capable wallets.
      const fibProofBatch = await stark.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(9),
      });
      const batchRes = await stark.proveAndVerify({
        circuit: fibDesc,
        proof: fibProofBatch,
        publicInputs: fibWit.publicInputs,
        signer,
        signingMode: 'wallet-batch',
        pollIntervalMs: 150,
      });
      assert.equal(batchRes.verified, true);
      assert.equal(batchRes.signingMode, 'wallet-batch');
      assert.equal(batchRes.counts.walletPrompts, 1);
      assert.equal(batchRes.sessionAddress, undefined);
      assert.equal(await stark.rpc.getAccountInfo(batchRes.proofAccount), null);
      console.log('E2E_WALLET_BATCH_OPTION', JSON.stringify({ timings: batchRes.timings, counts: batchRes.counts }));

      // Reuse already-computed fib proof with a distinct seed for fault scenarios (fast, tests on-chain paths).
      const fibProof2 = await stark.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(11),
      });

      // 4. Dropped-transaction retry: silently drop chunks #5 and #27 throughout round 1
      //    (forcing round 2 selective retry of ONLY those 2 chunks).
      const baseRpc = createKitRpc(RPC_URL, 'confirmed');
      let writeSendCounter = 0;
      const droppedChunkIndices = new Set([5, 27]);
      const droppedWireTxs = new Set();
      let round1DropUntil = 0;
      const dropRpc = {
        ...baseRpc,
        async sendTransaction(txBase64, opts) {
          if (txBase64.length > 500) {
            if (droppedWireTxs.has(txBase64) && Date.now() < round1DropUntil) {
              return '1111111111111111111111111111111111111111111111111111111111111111';
            }
            const idx = writeSendCounter++;
            if (droppedChunkIndices.has(idx)) {
              droppedWireTxs.add(txBase64);
              if (round1DropUntil === 0) round1DropUntil = Date.now() + 3_500;
              return '1111111111111111111111111111111111111111111111111111111111111111';
            }
          }
          return baseRpc.sendTransaction(txBase64, opts);
        },
      };
      const dropClient = createSolmathStark({
        rpc: dropRpc,
        cluster: 'localnet',
        programs: DEVNET_PROGRAMS,
        concurrency: 8,
      });
      const dropRes = await dropClient.proveAndVerify({
        circuit: fibDesc,
        proof: fibProof2,
        publicInputs: fibWit.publicInputs,
        signer,
        roundTimeoutMs: 3_500,
        pollIntervalMs: 150,
      });
      assert.equal(dropRes.verified, true);
      assert.equal(dropRes.counts.retriedChunks, 2);
      assert.equal(await baseRpc.getAccountInfo(dropRes.proofAccount), null);
      dropClient.dispose();
      console.log('E2E_DROPPED_RETRY', JSON.stringify({ retriedChunks: dropRes.counts.retriedChunks, timings: dropRes.timings }));

      // 5. Session reload mid-upload then resume (wallet-signature AES-256-GCM persisted session key):
      //    abort after 30 chunks, create BRAND NEW client simulating page reload, resume with 0 extra tx prompts,
      //    upload only missing chunks, verify, close, sweep -> 0 lamports left in session account!
      const fibProof3 = await stark.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(19),
      });
      const sharedSessionStore = createMemorySessionStore();
      let sentWrites = 0;
      const abortRpc = {
        ...baseRpc,
        async sendTransaction(txBase64, opts) {
          if (txBase64.length > 500) {
            if (sentWrites >= 30) {
              throw new Error('simulated page reload / network disconnect');
            }
            sentWrites++;
          }
          return baseRpc.sendTransaction(txBase64, opts);
        },
      };
      const clientBeforeReload = createSolmathStark({
        rpc: abortRpc,
        cluster: 'localnet',
        programs: DEVNET_PROGRAMS,
        concurrency: 4,
        sessionStore: sharedSessionStore,
        sessionRecoveryMode: 'wallet-signature',
      });
      let savedHandleJson = '';
      const promptsBeforeReloadTest = singleSignCalls;
      await assert.rejects(
        () =>
          clientBeforeReload.proveAndVerify({
            circuit: fibDesc,
            proof: fibProof3,
            publicInputs: fibWit.publicInputs,
            signer: singleSignUser,
            maxRounds: 1,
            roundTimeoutMs: 4_000,
            pollIntervalMs: 150,
            onHandle: (h) => {
              savedHandleJson = JSON.stringify(h);
            },
          }),
        (err) => err instanceof UploadError && err.code === 'UPLOAD_ROUNDS_EXHAUSTED',
      );
      clientBeforeReload.dispose();
      assert.equal(singleSignCalls, promptsBeforeReloadTest + 1, 'initial funding takes 1 tx prompt');
      assert.ok(savedHandleJson.length > 0);
      const restoredHandle = JSON.parse(savedHandleJson);
      assert.ok(restoredHandle.sessionAddress);
      // Confirm persisted handle never contains any secret key fields.
      assert.equal('secret' in restoredHandle, false);
      assert.equal('seedBytes' in restoredHandle, false);

      // Fresh client instance simulating a reloaded browser page (only encrypted store survives).
      const clientAfterReload = createSolmathStark({
        rpc: RPC_URL,
        cluster: 'localnet',
        programs: DEVNET_PROGRAMS,
        concurrency: 8,
        sessionStore: sharedSessionStore,
        sessionRecoveryMode: 'wallet-signature',
      });
      const pendingBeforeResume = await clientAfterReload.listPendingSessions(singleSignUser.address);
      assert.equal(pendingBeforeResume.length, 1);
      assert.equal(pendingBeforeResume[0].sessionAddress, restoredHandle.sessionAddress);

      const inspected = await clientAfterReload.inspectUpload({
        circuit: fibDesc,
        proof: fibProof3,
        payer: restoredHandle.sessionAddress,
      });
      assert.equal(inspected.accountExists, true);
      assert.ok(inspected.confirmedChunks.length >= 30 && inspected.confirmedChunks.length < 62);
      assert.equal(inspected.missingChunks.length, 62 - inspected.confirmedChunks.length);

      const resumedRes = await clientAfterReload.proveAndVerify({
        circuit: fibDesc,
        proof: fibProof3,
        publicInputs: fibWit.publicInputs,
        signer: singleSignUser,
        resume: restoredHandle,
        pollIntervalMs: 150,
      });
      assert.equal(resumedRes.verified, true);
      assert.equal(resumedRes.counts.uploadedChunks, inspected.missingChunks.length); // Only missing chunks were sent!
      assert.equal(resumedRes.counts.walletPrompts, 0, 'resumed session needs 0 extra wallet tx prompts');
      assert.equal(singleSignCalls, promptsBeforeReloadTest + 1);
      assert.equal(await baseRpc.getAccountInfo(resumedRes.proofAccount), null);
      assert.equal(await baseRpc.getBalance(restoredHandle.sessionAddress), 0n);
      assert.equal((await clientAfterReload.listPendingSessions(singleSignUser.address)).length, 0);
      clientAfterReload.dispose();
      console.log('E2E_SESSION_RELOAD_RESUME', JSON.stringify({ uploadedAfterReload: resumedRes.counts.uploadedChunks, sessionRemaining: 0, timings: resumedRes.timings }));

      // 5b. Failure mid-upload -> explicit recoverSession() closes staging account and sweeps ALL funds back!
      const fibProofRecover = await stark.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(21),
      });
      const recoverStore = createMemorySessionStore();
      let recoverSentWrites = 0;
      const crashRpc = {
        ...baseRpc,
        async sendTransaction(txBase64, opts) {
          if (txBase64.length > 500) {
            if (recoverSentWrites >= 15) {
              throw new Error('simulated crash mid-upload');
            }
            recoverSentWrites++;
          }
          return baseRpc.sendTransaction(txBase64, opts);
        },
      };
      const crashClient = createSolmathStark({
        rpc: crashRpc,
        cluster: 'localnet',
        programs: DEVNET_PROGRAMS,
        concurrency: 4,
        sessionStore: recoverStore,
        sessionRecoveryMode: 'wallet-signature',
      });
      const userBalBeforeCrash = await baseRpc.getBalance(singleSignUser.address);
      let crashedSessionAddr = '';
      let crashedProofAccount = '';
      await assert.rejects(
        () =>
          crashClient.proveAndVerify({
            circuit: fibDesc,
            proof: fibProofRecover,
            publicInputs: fibWit.publicInputs,
            signer: singleSignUser,
            maxRounds: 1,
            roundTimeoutMs: 4_000,
            pollIntervalMs: 150,
            onHandle: (h) => {
              crashedSessionAddr = h.sessionAddress;
              crashedProofAccount = h.proofAccount;
            },
          }),
        (err) => err instanceof UploadError && err.code === 'UPLOAD_ROUNDS_EXHAUSTED',
      );
      crashClient.dispose();
      assert.ok(crashedSessionAddr);
      assert.ok((await baseRpc.getAccountInfo(crashedProofAccount)) !== null, 'staging account open before recovery');

      const recoverClient = createSolmathStark({
        rpc: RPC_URL,
        cluster: 'localnet',
        programs: DEVNET_PROGRAMS,
        sessionStore: recoverStore,
        sessionRecoveryMode: 'wallet-signature',
      });
      const recRes = await recoverClient.recoverSession(crashedSessionAddr, {
        signer: singleSignUser,
        pollIntervalMs: 150,
      });
      assert.equal(recRes.sessionAddress, crashedSessionAddr);
      assert.equal(recRes.closedAccounts.length, 1);
      assert.equal(recRes.closedAccounts[0], crashedProofAccount);
      assert.ok(recRes.recoveredLamports > 400_000_000n);
      assert.equal(recRes.remainingSessionLamports, 0n);
      assert.equal(await baseRpc.getAccountInfo(crashedProofAccount), null);
      assert.equal(await baseRpc.getBalance(crashedSessionAddr), 0n);
      assert.equal((await recoverClient.listPendingSessions(singleSignUser.address)).length, 0);
      const userBalAfterRecover = await baseRpc.getBalance(singleSignUser.address);
      // Net cost of the aborted run should only be ~20 tx fees (< 200,000 lamports), NOT 410M lamports rent!
      assert.ok(
        userBalBeforeCrash - userBalAfterRecover < 300_000n,
        `expected full rent recovery, lost ${userBalBeforeCrash - userBalAfterRecover} lamports`,
      );
      recoverClient.dispose();
      console.log(
        'E2E_SESSION_CRASH_RECOVER',
        JSON.stringify({
          recoveredLamports: Number(recRes.recoveredLamports),
          netLostLamports: Number(userBalBeforeCrash - userBalAfterRecover),
          sessionRemaining: 0,
        }),
      );

      // 6. Tampered chunk detected before VERIFY + automatic staging close + session sweep-back (0 lamports left!).
      const fibProof4 = await stark.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(23),
      });
      let proofAccForTamper = '';
      let sessionAccForTamper = '';
      const tamperOffset = 11 * CHUNK_BYTES + 7;
      const tamperRpc = {
        ...baseRpc,
        async getAccountInfo(addr, comm) {
          const acc = await baseRpc.getAccountInfo(addr, comm);
          if (acc && addr === proofAccForTamper && acc.data.length === fibProof4.length) {
            const mutated = new Uint8Array(acc.data);
            mutated[tamperOffset] ^= 0x04;
            return { ...acc, data: mutated };
          }
          return acc;
        },
      };
      const tamperClient = createSolmathStark({
        rpc: tamperRpc,
        cluster: 'localnet',
        programs: DEVNET_PROGRAMS,
        concurrency: 8,
      });
      await assert.rejects(
        () =>
          tamperClient.proveAndVerify({
            circuit: fibDesc,
            proof: fibProof4,
            publicInputs: fibWit.publicInputs,
            signer: singleSignUser,
            pollIntervalMs: 150,
            onHandle: (h) => {
              proofAccForTamper = h.proofAccount;
              sessionAccForTamper = h.sessionAddress;
            },
          }),
        (err) =>
          err instanceof UploadIntegrityError &&
          err.differingChunks.includes(11) &&
          err.firstDiffOffset === tamperOffset,
      );
      // Confirm tampered staging account was closed AND session account swept down to 0 lamports!
      assert.equal(await baseRpc.getAccountInfo(proofAccForTamper), null);
      assert.equal(await baseRpc.getBalance(sessionAccForTamper), 0n);
      tamperClient.dispose();
      console.log('E2E_TAMPER_DETECTED', JSON.stringify({ chunk: 11, offset: tamperOffset, refunded: true, sessionRemaining: 0 }));

      // 7. Wrong public input rejected on chain with typed ProofRejectedError + diagnostics explanation.
      const badPub = new Uint8Array(fibWit.publicInputs);
      badPub[0] ^= 1;
      const diagClient = createSolmathStark({
        rpc: RPC_URL,
        cluster: 'localnet',
        programs: DEVNET_PROGRAMS,
        concurrency: 8,
        diagnostics: {
          explainProof() {
            return {
              ok: false,
              stage: 'transcript',
              cause: 'public inputs do not match the Fiat-Shamir transcript committed in the proof',
            };
          },
        },
      });
      // First: local fast-fail check rejects before spending SOL.
      await assert.rejects(
        () =>
          diagClient.proveAndVerify({
            circuit: fibDesc,
            proof: fibProof4,
            publicInputs: badPub,
            signer,
          }),
        (err) => err instanceof ProofRejectedError && /public inputs do not match/.test(err.message),
      );
      // Second: bypass local check via resume flag so the on-chain verifier itself rejects it!
      await assert.rejects(
        () =>
          diagClient.proveAndVerify({
            circuit: fibDesc,
            proof: fibProof4,
            publicInputs: badPub,
            signer,
            signingMode: 'wallet-batch',
            resume: {
              version: 1,
              airIdHex: fibRes.airIdHex,
              airAddress: fibRes.airAddress,
              payer: signer.address,
              signingMode: 'wallet-batch',
              seed: 'pwrongpub001',
              proofAccount: fibRes.proofAccount,
              proofLength: fibProof4.length,
              proofSha256Hex: fibRes.proofSha256Hex,
              totalChunks: 62,
              confirmedChunks: [],
              stage: 'created',
            },
            pollIntervalMs: 150,
          }),
        (err) =>
          err instanceof ProofRejectedError &&
          err.stage === 'verify' &&
          typeof err.customCode === 'number' &&
          err.customCode >= 0x200 &&
          /public inputs do not match/.test(err.message),
      );
      diagClient.dispose();
      console.log('E2E_WRONG_PUBLIC_REJECTED', JSON.stringify({ rejectedOnChain: true }));

      // 8. Direct VERIFY mode (`caller: 'direct'`) in session mode (0 lamports left!).
      const fibProof5 = await stark.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(29),
      });
      const directRes = await stark.proveAndVerify({
        circuit: fibDesc,
        proof: fibProof5,
        publicInputs: fibWit.publicInputs,
        signer: singleSignUser,
        caller: 'direct',
        pollIntervalMs: 150,
      });
      assert.equal(directRes.verified, true);
      assert.equal(directRes.signingMode, 'session');
      assert.equal(directRes.returnData.magic, 'ASTKRES1');
      assert.equal(directRes.counts.walletPrompts, 1);
      assert.equal(await baseRpc.getBalance(directRes.sessionAddress), 0n);
      console.log('E2E_DIRECT_VERIFY', JSON.stringify({ cu: Number(directRes.computeUnits ?? 0n), sessionRemaining: 0, timings: directRes.timings }));

      // 9. Custom caller hook (`caller: { mode: 'custom', buildInstruction(...) }`) consuming a verified proof
      //    in the same flow, plus pluggable FeeSponsor test double (`createKeypairFeeSponsor`) in session mode
      //    (0 user wallet prompts, user balance unchanged, sponsor gets swept rent back!).
      const sponsorSigner = await generateTestSigner();
      await airdropAndConfirm(sponsorSigner.address);
      const sponsor = createKeypairFeeSponsor(sponsorSigner);
      const zeroSolUser = await generateTestSigner({ supportsBatchSign: false });
      let zeroSolPrompts = 0;
      const trackedZeroUser = {
        ...zeroSolUser,
        async signTransaction(tx) {
          zeroSolPrompts++;
          return zeroSolUser.signTransaction(tx);
        },
      };
      const sponsorBefore = await baseRpc.getBalance(sponsor.address);
      let customHookCalled = false;
      const fibProof6 = await stark.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(31),
      });
      const customRes = await stark.proveAndVerify({
        circuit: fibDesc,
        proof: fibProof6,
        publicInputs: fibWit.publicInputs,
        signer: trackedZeroUser,
        feeSponsor: sponsor,
        caller: {
          mode: 'custom',
          buildInstruction(ctx) {
            customHookCalled = true;
            assert.equal(ctx.airIdHex, fibRes.airIdHex);
            assert.equal(ctx.userAddress, zeroSolUser.address);
            // Application returns an instruction consuming the verified proof (here reusing direct VERIFY
            // or an application CPI instruction).
            return ctx.verifyInstruction;
          },
        },
        pollIntervalMs: 150,
      });
      assert.equal(customRes.verified, true);
      assert.equal(customHookCalled, true);
      assert.equal(customRes.sponsorAddress, sponsor.address);
      assert.equal(customRes.counts.walletPrompts, 0, 'sponsored custom-caller session requires 0 user prompts');
      assert.equal(zeroSolPrompts, 0);
      assert.equal(await baseRpc.getBalance(zeroSolUser.address), 0n);
      assert.equal(await baseRpc.getBalance(customRes.sessionAddress), 0n);
      assert.equal(sponsor.calls.length, 1);
      assert.equal(sponsor.calls[0].kind, 'fund');
      const sponsorAfter = await baseRpc.getBalance(sponsor.address);
      const sponsorSpent = sponsorBefore - sponsorAfter;
      assert.ok(sponsorSpent > 0n && sponsorSpent < 2_000_000n, `sponsor net spend ${sponsorSpent} should be fees only`);
      console.log('E2E_CUSTOM_CALLER_SPONSORED', JSON.stringify({
        userPrompts: customRes.counts.walletPrompts,
        sponsorSpentLamports: Number(sponsorSpent),
        sessionRemaining: 0,
      }));

      // 10. Custom caller CPI instruction (invoking example caller via buildInstruction)
      //     + wallet-batch FeeSponsor co-signing.
      const batchUser = await generateTestSigner();
      await airdropAndConfirm(batchUser.address);
      const customRecord = await deriveCreateWithSeedAddress(batchUser.address, RECORD_SEED, DEVNET_PROGRAMS.caller);
      const recRent = await baseRpc.getMinimumBalanceForRentExemption(RECORD_BYTES);
      const batchSponsor = createKeypairFeeSponsor(sponsorSigner);
      const sponsoredBatchRes = await stark.proveAndVerify({
        circuit: fibDesc,
        proof: fibProof6,
        publicInputs: fibWit.publicInputs,
        signer: batchUser,
        signingMode: 'wallet-batch',
        feeSponsor: batchSponsor,
        caller: {
          mode: 'custom',
          buildInstruction(ctx) {
            return [
              createAccountWithSeedInstruction({
                payer: ctx.userAddress,
                base: ctx.userAddress,
                newAccount: customRecord,
                seed: RECORD_SEED,
                lamports: recRent,
                space: RECORD_BYTES,
                owner: ctx.programs.caller,
              }),
              callerCheckInstruction({
                programs: ctx.programs,
                airId: ctx.airId,
                airAccount: ctx.airAccount,
                proofAccount: ctx.proofAccount,
                recordAccount: customRecord,
                authority: ctx.userAddress,
                publicSource: { kind: 'inline', bytes: ctx.publicInputs },
              }),
            ];
          },
        },
        pollIntervalMs: 150,
      });
      assert.equal(sponsoredBatchRes.verified, true);
      assert.equal(sponsoredBatchRes.signingMode, 'wallet-batch');
      assert.equal(sponsoredBatchRes.sponsorAddress, batchSponsor.address);
      assert.equal(batchSponsor.sponsoredTransactionCount, sponsoredBatchRes.counts.totalTransactions);
      const recAcc = await baseRpc.getAccountInfo(customRecord);
      assert.ok(recAcc && recAcc.data[0] === 1, 'custom caller CPI must record verdict=1 on chain');
      console.log('E2E_CUSTOM_CPI_WALLET_BATCH_SPONSOR', JSON.stringify({
        sponsoredTxs: batchSponsor.sponsoredTransactionCount,
        cu: Number(sponsoredBatchRes.computeUnits ?? 0n),
      }));

      // 11. Masked allowlist template: compile, register, witness, prove, and verify on chain!
      const alTpl = await stark.templates.allowlist.compile();
      assert.equal(alTpl.report.masked, true);
      const regAl = await stark.registerCircuit(alTpl.description, signer);
      assert.equal(regAl.alreadyRegistered, false);
      const alSecrets = [0, 1, 2, 3].map((i) => Array.from({ length: 10 }, (_, j) => 700 * i + j + 3));
      const alLeaves = await Promise.all(alSecrets.map((s) => stark.templates.merkleLeaf(s)));
      const alWit = await stark.templates.allowlist.witness(undefined, {
        secret: alSecrets[1],
        index: 1,
        leaves: alLeaves,
      });
      const alRes = await stark.proveAndVerify({
        circuit: alTpl.description,
        inputs: alWit.trace,
        publicInputs: alWit.publicInputs,
        signer: singleSignUser,
        seed: new Uint8Array(32).fill(41),
        pollIntervalMs: 150,
      });
      assert.equal(alRes.verified, true);
      assert.equal(alRes.returnData.magic, 'ASTKRES1');
      assert.equal(await baseRpc.getBalance(alRes.sessionAddress), 0n);
      console.log('E2E_MASKED_ALLOWLIST', JSON.stringify({
        proofBytes: alRes.proof.length,
        cu: Number(alRes.computeUnits ?? 0n),
        timings: alRes.timings,
      }));
    } finally {
      stark.dispose();
      val.stop();
    }
  },
);
