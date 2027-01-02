import assert from 'node:assert/strict';
import fs from 'node:fs';
import test from 'node:test';
import {
  DEVNET_PROGRAMS,
  RECORD_SEED,
  createSolmathStark,
  createKeypairSigner,
  deriveCreateWithSeedAddress,
  generateTestSigner,
} from '../dist/index.js';

// Read-only check runs when ASPIS_DEVNET_CHECK=1 or ASPIS_DEVNET_E2E=1.
// Write E2E runs when ASPIS_DEVNET_E2E=1 (funded via ASPIS_DEVNET_KEYPAIR_FILE or faucet).
// RPC URL comes from ASPIS_DEVNET_RPC_URL (defaults to public devnet) and is never printed.
const CHECK_ENABLED = process.env.ASPIS_DEVNET_CHECK === '1' || process.env.ASPIS_DEVNET_E2E === '1';
const WRITE_ENABLED = process.env.ASPIS_DEVNET_E2E === '1';
const RPC_URL = process.env.ASPIS_DEVNET_RPC_URL || 'https://api.devnet.solana.com';
const KEYPAIR_FILE = process.env.ASPIS_DEVNET_KEYPAIR_FILE || '';

async function requestFaucetAirdrop(address, lamports = 1_000_000_000) {
  const res = await fetch(RPC_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'requestAirdrop', params: [address, lamports] }),
  });
  const body = await res.json();
  if (body.error) {
    throw new Error(`Devnet faucet airdrop failed: ${body.error.message || JSON.stringify(body.error)}`);
  }
  const sig = body.result;
  for (let i = 0; i < 60; i++) {
    const stRes = await fetch(RPC_URL, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getSignatureStatuses', params: [[sig]] }),
    });
    const st = await stRes.json();
    const cs = st?.result?.value?.[0]?.confirmationStatus;
    if (cs === 'confirmed' || cs === 'finalized') return sig;
    await new Promise((r) => setTimeout(r, 500));
  }
  throw new Error('Devnet airdrop confirmation timed out');
}

async function loadTestSigner(supportsBatchSign = true) {
  if (KEYPAIR_FILE) {
    const raw = JSON.parse(fs.readFileSync(KEYPAIR_FILE, 'utf8'));
    return createKeypairSigner(Uint8Array.from(raw), { supportsBatchSign });
  }
  const s = await generateTestSigner({ supportsBatchSign });
  await requestFaucetAirdrop(s.address, 500_000_000);
  return s;
}

test(
  'Solana devnet read-only check: deployed programs, 3 registered AIRs, and live rent estimate',
  { skip: !CHECK_ENABLED && 'Set ASPIS_DEVNET_CHECK=1 to verify live devnet deployment' },
  async () => {
    const stark = createSolmathStark({
      rpc: RPC_URL,
      cluster: 'devnet',
      useWebSocket: false,
    });
    try {
      for (const [name, addr] of Object.entries(DEVNET_PROGRAMS)) {
        const acc = await stark.rpc.getAccountInfo(addr);
        assert.ok(acc && acc.executable, `devnet ${name} (${addr}) should be executable`);
      }

      const fib10 = await stark.demo.circuit('fib', 10, 13, 21);
      const fib12 = await stark.demo.circuit('fib', 12, 13, 21);
      const chain10 = await stark.demo.circuit('chain', 10, 13, 21);

      for (const [label, desc, expectCeiling] of [
        ['fib-n10', fib10, 609_619],
        ['fib-n12', fib12, 763_364],
        ['chain-n10', chain10, 999_016],
      ]) {
        const id = await stark.airId(desc);
        const st = await stark.airStatus(id);
        assert.equal(st.status, 'registered', `${label} should be registered on devnet`);
        assert.equal(st.verifyCeiling, expectCeiling, `${label} verifyCeiling mismatch`);
      }

      const est = await stark.estimate(fib10, undefined, { publicInputLength: 12, fetchRentFromRpc: true });
      assert.equal(est.registerStatus, 'ok');
      assert.ok(est.rentLamports.proofStagingRefundable > 100_000_000n);
      console.log(
        'DEVNET_READONLY_OK',
        JSON.stringify({
          programs: DEVNET_PROGRAMS,
          fib10ProofRentLamports: Number(est.rentLamports.proofStagingRefundable),
          fib10VerifyCeiling: est.computeUnits.verifyCeiling,
        }),
      );
    } finally {
      stark.dispose();
    }
  },
);

test(
  'Solana devnet E2E: baseline vs optimized upload + default session-key flow (fib-n10 & chain-n10)',
  { skip: !WRITE_ENABLED && 'Set ASPIS_DEVNET_E2E=1 to run against Solana devnet' },
  async () => {
    const batchSigner = await loadTestSigner(true);
    let singleSignPrompts = 0;
    const rawSingle = await loadTestSigner(false);
    const singleSignWallet = {
      ...rawSingle,
      async signTransaction(tx) {
        singleSignPrompts += 1;
        return rawSingle.signTransaction(tx);
      },
    };

    const optClient = createSolmathStark({
      rpc: RPC_URL,
      cluster: 'devnet',
      programs: DEVNET_PROGRAMS,
      concurrency: 16,
      useWebSocket: true,
    });
    const baseClient = createSolmathStark({
      rpc: RPC_URL,
      cluster: 'devnet',
      programs: DEVNET_PROGRAMS,
      concurrency: 8,
      useWebSocket: false,
    });

    try {
      const fibDesc = await optClient.demo.circuit('fib', 10, 13, 21);
      const chainDesc = await optClient.demo.circuit('chain', 10, 13, 21);

      const fibWit = await optClient.demo.fibWitness(10, 2, 3);
      const chainInit = Uint32Array.from({ length: 24 }, (_, i) => 1000 + 17 * i);
      const chainWit = await optClient.demo.chainWitness(10, chainInit);

      // Generate proofs once so upload+verify benchmarks compare pure network/chain time.
      const fibProofBase = await optClient.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(31),
      });
      const fibProofOptBatch = await optClient.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(37),
      });
      const fibProofSession = await optClient.prove(fibDesc, fibWit.trace, fibWit.publicInputs, {
        seed: new Uint8Array(32).fill(41),
      });
      const chainProofSession = await optClient.prove(chainDesc, chainWit.trace, chainWit.publicInputs, {
        seed: new Uint8Array(32).fill(43),
      });

      // 1. BEFORE baseline (Round-1 settings: concurrency=8, HTTP poll=400ms, rebroadcast=2500ms, simulate=true, no WS).
      const baseRes = await baseClient.proveAndVerify({
        circuit: fibDesc,
        proof: fibProofBase,
        publicInputs: fibWit.publicInputs,
        signer: batchSigner,
        signingMode: 'wallet-batch',
        concurrency: 8,
        pollIntervalMs: 400,
        rebroadcastIntervalMs: 2_500,
        simulate: true,
        roundTimeoutMs: 25_000,
      });
      assert.equal(baseRes.verified, true);
      assert.equal(baseRes.returnData.magic, 'ASTKRES1');
      assert.equal(baseRes.counts.walletPrompts, 1);
      assert.equal(await optClient.rpc.getAccountInfo(baseRes.proofAccount), null);
      console.log(
        'DEVNET_BASELINE_FIB_N10',
        JSON.stringify({
          mode: baseRes.signingMode,
          verifySig: baseRes.signatures.verify,
          closeSig: baseRes.signatures.close,
          slot: Number(baseRes.slot),
          cu: Number(baseRes.computeUnits ?? 0n),
          rentRefundedLamports: Number(baseRes.rentRefundedLamports),
          timings: baseRes.timings,
          counts: baseRes.counts,
          uploadProfile: baseRes.uploadProfile,
        }),
      );

      // 2. AFTER optimized wallet-batch (concurrency=16, WS+batched poll=150ms, rebroadcast=1000ms, cached blockhash).
      const optBatchRes = await optClient.proveAndVerify({
        circuit: fibDesc,
        proof: fibProofOptBatch,
        publicInputs: fibWit.publicInputs,
        signer: batchSigner,
        signingMode: 'wallet-batch',
        concurrency: 16,
        pollIntervalMs: 150,
        rebroadcastIntervalMs: 1_000,
        roundTimeoutMs: 25_000,
      });
      assert.equal(optBatchRes.verified, true);
      assert.equal(optBatchRes.returnData.magic, 'ASTKRES1');
      assert.equal(optBatchRes.counts.walletPrompts, 1);
      assert.equal(await optClient.rpc.getAccountInfo(optBatchRes.proofAccount), null);
      console.log(
        'DEVNET_OPTIMIZED_BATCH_FIB_N10',
        JSON.stringify({
          mode: optBatchRes.signingMode,
          verifySig: optBatchRes.signatures.verify,
          closeSig: optBatchRes.signatures.close,
          slot: Number(optBatchRes.slot),
          cu: Number(optBatchRes.computeUnits ?? 0n),
          rentRefundedLamports: Number(optBatchRes.rentRefundedLamports),
          timings: optBatchRes.timings,
          counts: optBatchRes.counts,
          uploadProfile: optBatchRes.uploadProfile,
        }),
      );

      // 3. Default SESSION-KEY flow on a SINGLE-SIGN wallet (`supportsBatchSign: false`) — Fibonacci n=10!
      const fibSessionRes = await optClient.proveAndVerify({
        circuit: fibDesc,
        proof: fibProofSession,
        publicInputs: fibWit.publicInputs,
        signer: singleSignWallet,
        concurrency: 16,
        pollIntervalMs: 150,
        rebroadcastIntervalMs: 1_000,
        roundTimeoutMs: 25_000,
      });
      assert.equal(fibSessionRes.verified, true);
      assert.equal(fibSessionRes.signingMode, 'session');
      assert.equal(fibSessionRes.counts.walletPrompts, 1);
      assert.equal(singleSignPrompts, 1);
      assert.equal(fibSessionRes.returnData.magic, 'ASTKRES1');
      assert.equal(fibSessionRes.returnData.verdict, 1);
      assert.ok(fibSessionRes.sessionAddress);
      assert.equal(
        fibSessionRes.recordAccount,
        await deriveCreateWithSeedAddress(singleSignWallet.address, RECORD_SEED, DEVNET_PROGRAMS.caller),
      );
      assert.equal(await optClient.rpc.getAccountInfo(fibSessionRes.proofAccount), null);
      assert.equal(await optClient.rpc.getBalance(fibSessionRes.sessionAddress), 0n);
      console.log(
        'DEVNET_SESSION_FIB_N10',
        JSON.stringify({
          mode: fibSessionRes.signingMode,
          sessionAddress: fibSessionRes.sessionAddress,
          fundSig: fibSessionRes.signatures.fund,
          verifySig: fibSessionRes.signatures.verify,
          closeSig: fibSessionRes.signatures.close,
          sweepSig: fibSessionRes.signatures.sweep,
          slot: Number(fibSessionRes.slot),
          cu: Number(fibSessionRes.computeUnits ?? 0n),
          rentRefundedLamports: Number(fibSessionRes.rentRefundedLamports),
          sessionFundedLamports: Number(fibSessionRes.sessionFundedLamports ?? 0n),
          sessionSweptLamports: Number(fibSessionRes.sessionSweptLamports ?? 0n),
          sessionRemainingLamports: 0,
          timings: fibSessionRes.timings,
          counts: fibSessionRes.counts,
          uploadProfile: fibSessionRes.uploadProfile,
        }),
      );

      // 4. Default SESSION-KEY flow on a SINGLE-SIGN wallet — Poseidon2 chain n=10 (72,696 B, 192 B inline public inputs)!
      const chainSessionRes = await optClient.proveAndVerify({
        circuit: chainDesc,
        proof: chainProofSession,
        publicInputs: chainWit.publicInputs,
        signer: singleSignWallet,
        concurrency: 16,
        pollIntervalMs: 150,
        rebroadcastIntervalMs: 1_000,
        roundTimeoutMs: 25_000,
      });
      assert.equal(chainSessionRes.verified, true);
      assert.equal(chainSessionRes.signingMode, 'session');
      assert.equal(chainSessionRes.counts.walletPrompts, 1);
      assert.equal(singleSignPrompts, 2);
      assert.equal(chainSessionRes.returnData.magic, 'ASTKRES1');
      assert.equal(chainSessionRes.returnData.verdict, 1);
      assert.ok(chainSessionRes.sessionAddress);
      assert.equal(await optClient.rpc.getAccountInfo(chainSessionRes.proofAccount), null);
      assert.equal(await optClient.rpc.getBalance(chainSessionRes.sessionAddress), 0n);
      console.log(
        'DEVNET_SESSION_CHAIN_N10',
        JSON.stringify({
          mode: chainSessionRes.signingMode,
          sessionAddress: chainSessionRes.sessionAddress,
          fundSig: chainSessionRes.signatures.fund,
          verifySig: chainSessionRes.signatures.verify,
          closeSig: chainSessionRes.signatures.close,
          sweepSig: chainSessionRes.signatures.sweep,
          slot: Number(chainSessionRes.slot),
          cu: Number(chainSessionRes.computeUnits ?? 0n),
          rentRefundedLamports: Number(chainSessionRes.rentRefundedLamports),
          sessionFundedLamports: Number(chainSessionRes.sessionFundedLamports ?? 0n),
          sessionSweptLamports: Number(chainSessionRes.sessionSweptLamports ?? 0n),
          sessionRemainingLamports: 0,
          timings: chainSessionRes.timings,
          counts: chainSessionRes.counts,
          uploadProfile: chainSessionRes.uploadProfile,
        }),
      );
    } finally {
      optClient.dispose();
      baseClient.dispose();
    }
  },
);
