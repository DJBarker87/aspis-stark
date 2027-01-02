import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  AIR_ERROR_NAMES,
  AIR_HEADER_BYTES,
  AIR_MAGIC,
  CHUNK_BYTES,
  DEVNET_PROGRAMS,
  EphemeralSessionKey,
  PACKET_BYTES,
  STATE_REGISTERED,
  WRITE_COMPUTE_UNITS,
  WalletError,
  computeBudgetInstructions,
  computeWriteChunkBytes,
  createSolmathStark,
  createEphemeralKeyProtector,
  deriveAirPda,
  deriveCreateWithSeedAddress,
  generateTestSigner,
  mapProgramError,
  sha256,
  stagingSeed,
  systemTransferInstruction,
  uploadWriteInstruction,
} from '../dist/index.js';
import { buildUnsignedTransaction } from '../dist/tx.js';

function fakeRegisteredAirAccount(airId, descLen = 327, ceiling = 609_619) {
  const buf = new Uint8Array(AIR_HEADER_BYTES + descLen);
  buf.set(new TextEncoder().encode(AIR_MAGIC), 0);
  buf[8] = STATE_REGISTERED;
  buf[9] = 255;
  new DataView(buf.buffer).setUint32(12, descLen, true);
  new DataView(buf.buffer).setBigUint64(16, BigInt(ceiling), true);
  buf.set(airId, 32);
  return {
    data: buf,
    owner: DEVNET_PROGRAMS.verifier,
    lamports: 4_000_000n,
    executable: false,
  };
}

test('review_b_finding_js_legacy_write_exceeds_packet_limit_with_priority_fee', async () => {
  // Regression test for B2: staging WRITE chunks are sized against PACKET_BYTES (1,232)
  // for the actual instruction set (including ComputeBudget priority-fee instructions).
  const signer = await generateTestSigner();
  const sponsor = await generateTestSigner();
  const payload = new Uint8Array(CHUNK_BYTES * 2 + 17).fill(0x5a);
  const { seed } = await stagingSeed('p', payload);
  const targetAccount = await deriveCreateWithSeedAddress(signer.address, seed, DEVNET_PROGRAMS.upload);

  const chunkNoFee = computeWriteChunkBytes({
    feePayer: signer.address,
    payer: signer.address,
    targetAccount,
    uploadProgram: DEVNET_PROGRAMS.upload,
    seed,
    priorityFeeMicroLamports: 0n,
  });
  assert.equal(chunkNoFee, CHUNK_BYTES);

  const chunkWithFee = computeWriteChunkBytes({
    feePayer: signer.address,
    payer: signer.address,
    targetAccount,
    uploadProgram: DEVNET_PROGRAMS.upload,
    seed,
    priorityFeeMicroLamports: 1_000n,
  });
  assert.ok(chunkWithFee < CHUNK_BYTES, `expected chunk < ${CHUNK_BYTES}, got ${chunkWithFee}`);

  const wireWithFee = buildUnsignedTransaction({
    feePayer: signer.address,
    lifetime: { blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 1000n },
    instructions: [
      ...computeBudgetInstructions({
        computeUnitLimit: WRITE_COMPUTE_UNITS,
        priorityFeeMicroLamports: 1_000n,
      }),
      uploadWriteInstruction({
        uploadProgram: DEVNET_PROGRAMS.upload,
        targetAccount,
        payer: signer.address,
        seed,
        offset: 0,
        chunk: payload.subarray(0, chunkWithFee),
      }),
    ],
  });
  assert.ok(wireWithFee.length <= PACKET_BYTES, `wire tx ${wireWithFee.length} > ${PACKET_BYTES}`);

  // Also check distinct feePayer (sponsored wallet-batch) + priority fee.
  const chunkSponsoredFee = computeWriteChunkBytes({
    feePayer: sponsor.address,
    payer: signer.address,
    targetAccount,
    uploadProgram: DEVNET_PROGRAMS.upload,
    seed,
    priorityFeeMicroLamports: 1_000n,
  });
  const wireSponsored = buildUnsignedTransaction({
    feePayer: sponsor.address,
    lifetime: { blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 1000n },
    instructions: [
      ...computeBudgetInstructions({
        computeUnitLimit: WRITE_COMPUTE_UNITS,
        priorityFeeMicroLamports: 1_000n,
      }),
      uploadWriteInstruction({
        uploadProgram: DEVNET_PROGRAMS.upload,
        targetAccount,
        payer: signer.address,
        seed,
        offset: 0,
        chunk: payload.subarray(0, chunkSponsoredFee),
      }),
    ],
  });
  assert.ok(wireSponsored.length <= PACKET_BYTES, `sponsored wire tx ${wireSponsored.length} > ${PACKET_BYTES}`);

  // End-to-end proveAndVerify with priorityFeeMicroLamports > 0n sends all txs <= 1,232 bytes.
  const fakeAir = new Uint8Array(327).fill(0x41);
  const fakeAirId = await sha256(fakeAir);
  const { address: airAddress } = await deriveAirPda(DEVNET_PROGRAMS.verifier, fakeAirId);
  const publicInputs = new Uint8Array(12);
  const pubHash = await sha256(publicInputs);
  const expectedRes = new Uint8Array(73);
  expectedRes.set(new TextEncoder().encode('ASTKRES1'), 0);
  expectedRes.set(fakeAirId, 8);
  expectedRes.set(pubHash, 40);
  expectedRes[72] = 1;
  const sentSizes = [];
  let sigIdx = 0;

  const rpc = {
    async getLatestBlockhash() {
      return { blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 1000n };
    },
    async getAccountInfo(address) {
      if (address === airAddress) return fakeRegisteredAirAccount(fakeAirId, fakeAir.length);
      return null;
    },
    async getMinimumBalanceForRentExemption(len) {
      return 890_880n + 6_960n * BigInt(len);
    },
    async simulateTransaction() {
      return { err: null, logs: [], unitsConsumed: 1000n, returnData: null };
    },
    async sendTransaction(b64) {
      const raw = Buffer.from(b64, 'base64');
      sentSizes.push(raw.length);
      assert.ok(raw.length <= PACKET_BYTES, `sent tx ${raw.length} > ${PACKET_BYTES}`);
      sigIdx += 1;
      return `sig${sigIdx}`;
    },
    async getSignatureStatuses(sigs) {
      return sigs.map(() => ({ slot: 1n, confirmations: 1, err: null, confirmationStatus: 'confirmed' }));
    },
    async getTransaction() {
      return {
        slot: 1n,
        err: null,
        fee: 5_000n,
        computeUnitsConsumed: 500_000n,
        logs: [],
        returnData: { programId: DEVNET_PROGRAMS.verifier, data: expectedRes },
      };
    },
  };

  const client = createSolmathStark({
    rpc,
    cluster: 'devnet',
    priorityFeeMicroLamports: 1_000n,
    useWebSocket: false,
  });
  try {
    const res = await client.proveAndVerify({
      circuit: fakeAir,
      proof: payload,
      publicInputs,
      signer,
      signingMode: 'wallet-batch',
      caller: 'direct',
      verifyReadback: false,
      simulate: false,
      pollIntervalMs: 1,
    });
    assert.equal(res.verified, true);
    assert.ok(sentSizes.length >= 4);
    assert.ok(sentSizes.every((n) => n <= PACKET_BYTES));
  } finally {
    client.dispose();
  }
});

test('review_b_finding_js_session_key_signs_after_zeroize', async () => {
  // Regression test for B4: generate() clears its temporary seed buffer and zeroize()
  // disables signing on sessionKey.signer (signTransaction, signAllTransactions, signMessage).
  const capturedSeeds = [];
  const origGetRandomValues = globalThis.crypto.getRandomValues.bind(globalThis.crypto);
  globalThis.crypto.getRandomValues = (arr) => {
    const res = origGetRandomValues(arr);
    if (arr instanceof Uint8Array && arr.length === 32) {
      capturedSeeds.push(arr);
    }
    return res;
  };
  let sessionKey;
  try {
    sessionKey = await EphemeralSessionKey.generate();
  } finally {
    globalThis.crypto.getRandomValues = origGetRandomValues;
  }
  assert.equal(capturedSeeds.length, 1);
  assert.ok(
    capturedSeeds[0].every((b) => b === 0),
    'EphemeralSessionKey.generate() must clear its temporary seed buffer',
  );

  const dest = (await generateTestSigner()).address;
  const protector = createEphemeralKeyProtector();

  sessionKey.zeroize();
  assert.equal(sessionKey.isZeroized, true);

  // wrap() refuses after zeroize().
  await assert.rejects(
    () => sessionKey.wrap(protector, dest),
    (err) => err instanceof WalletError && err.code === 'SESSION_KEY_ZEROIZED',
  );

  // sessionKey.signer must also refuse signTransaction, signAllTransactions, and signMessage.
  const unsigned = buildUnsignedTransaction({
    feePayer: sessionKey.address,
    lifetime: { blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 1000n },
    instructions: [
      systemTransferInstruction({
        from: sessionKey.address,
        to: dest,
        lamports: 1_000n,
      }),
    ],
  });
  await assert.rejects(
    () => sessionKey.signer.signTransaction(unsigned),
    (err) => err instanceof WalletError && err.code === 'SESSION_KEY_ZEROIZED',
  );
  await assert.rejects(
    () => sessionKey.signer.signAllTransactions([unsigned]),
    (err) => err instanceof WalletError && err.code === 'SESSION_KEY_ZEROIZED',
  );
  await assert.rejects(
    () => sessionKey.signer.signMessage(new Uint8Array([1, 2, 3])),
    (err) => err instanceof WalletError && err.code === 'SESSION_KEY_ZEROIZED',
  );
});

test('review_b_finding_js_air_error_names_missing_v2_variants', () => {
  // Regression test for B6: AIR_ERROR_NAMES must match `pub enum Error` in
  // `crates/solmath-stark-air/src/air.rs` variant for variant in exact order.
  const testDir = path.dirname(fileURLToPath(import.meta.url));
  const airRsPath = path.resolve(testDir, '../../../crates/solmath-stark-air/src/air.rs');
  const airRs = fs.readFileSync(airRsPath, 'utf8');
  const enumMatch = airRs.match(/pub enum Error\s*\{([\s\S]*?)\n\}/);
  assert.ok(enumMatch, 'failed to locate `pub enum Error` in crates/solmath-stark-air/src/air.rs');
  const rustVariants = enumMatch[1]
    .split('\n')
    .map((line) => line.replace(/\/\/.*$/, '').trim())
    .filter((line) => line.length > 0)
    .map((line) => line.replace(/,$/, '').trim());

  assert.deepEqual([...AIR_ERROR_NAMES], rustVariants);
  assert.equal(AIR_ERROR_NAMES.length, 40);
  const mapped = mapProgramError({ InstructionError: [0, { Custom: 0x126 }] }, 'register');
  assert.equal(mapped.code, 'Register:ScopeHelperAlias');
  const mappedS12 = mapProgramError({ InstructionError: [0, { Custom: 0x127 }] }, 'register');
  assert.equal(mappedS12.code, 'Register:ScopeDomains');
});

test('review_b_finding_js_sweep_uses_stale_blockhash_after_slow_upload', async () => {
  const signer = await generateTestSigner();
  const fakeAir = new Uint8Array(327).fill(0x42);
  const fakeAirId = await sha256(fakeAir);
  const { address: airAddress } = await deriveAirPda(DEVNET_PROGRAMS.verifier, fakeAirId);
  const proof = new Uint8Array(100).fill(0x33);
  const publicInputs = new Uint8Array(12);
  const pubHash = await sha256(publicInputs);
  const expectedRes = new Uint8Array(73);
  expectedRes.set(new TextEncoder().encode('ASTKRES1'), 0);
  expectedRes.set(fakeAirId, 8);
  expectedRes.set(pubHash, 40);
  expectedRes[72] = 1;

  // Distinct valid base58 blockhashes returned sequentially by getLatestBlockhash().
  const blockhashes = [
    '11111111111111111111111111111112', // BH0: initial (before upload)
    '11111111111111111111111111111113', // BH1: retry round
    '11111111111111111111111111111114', // BH2: verify+close refresh after >35s
  ];
  let bhIdx = 0;
  let sendCount = 0;
  let failedFirstWrite = false;
  const sentTxBytes = [];
  const origPerfNow = performance.now.bind(performance);
  let clockOffsetMs = 0;
  performance.now = () => origPerfNow() + clockOffsetMs;

  const rpc = {
    async getLatestBlockhash() {
      const hash = blockhashes[Math.min(bhIdx, blockhashes.length - 1)];
      bhIdx += 1;
      return { blockhash: hash, lastValidBlockHeight: 1000n };
    },
    async getAccountInfo(address) {
      if (address === airAddress) return fakeRegisteredAirAccount(fakeAirId, fakeAir.length);
      return null;
    },
    async getBalance() {
      return 500_000_000n;
    },
    async getMinimumBalanceForRentExemption(len) {
      return 890_880n + 6_960n * BigInt(len);
    },
    async simulateTransaction() {
      return { err: null, logs: [], unitsConsumed: 1000n, returnData: null };
    },
    async sendTransaction(b64) {
      sendCount += 1;
      const raw = new Uint8Array(Buffer.from(b64, 'base64'));
      sentTxBytes.push(raw);
      // Drop the first proof write (tx #3: 1=fund, 2=create, 3=write) to trigger retry + >35s refresh.
      if (sendCount === 3 && !failedFirstWrite) {
        failedFirstWrite = true;
        clockOffsetMs += 40_000;
        throw new Error('simulated drop');
      }
      return `sig${sendCount}`;
    },
    async getSignatureStatuses(sigs) {
      return sigs.map(() => ({ slot: 1n, confirmations: 1, err: null, confirmationStatus: 'confirmed' }));
    },
    async getTransaction() {
      return {
        slot: 1n,
        err: null,
        fee: 5_000n,
        computeUnitsConsumed: 500_000n,
        logs: [],
        returnData: { programId: DEVNET_PROGRAMS.verifier, data: expectedRes },
      };
    },
  };

  const client = createSolmathStark({
    rpc,
    cluster: 'devnet',
    useWebSocket: false,
  });
  try {
    await client.proveAndVerify({
      circuit: fakeAir,
      proof,
      publicInputs,
      signer,
      signingMode: 'session',
      caller: 'direct',
      verifyReadback: false,
      simulate: false,
      pollIntervalMs: 1,
      roundTimeoutMs: 500,
    });
  } finally {
    performance.now = origPerfNow;
    client.dispose();
  }

  // Last two txs are close (signed with refreshed BH2) and sweep (bug: still uses stale BH0).
  const bh0Bytes = new Uint8Array(32);
  bh0Bytes[31] = 1; // base58 '111...12'
  const bh2Bytes = new Uint8Array(32);
  bh2Bytes[31] = 3; // base58 '111...14'
  const containsBytes = (haystack, needle) => {
    for (let i = 0; i <= haystack.length - needle.length; i++) {
      let ok = true;
      for (let j = 0; j < needle.length; j++) {
        if (haystack[i + j] !== needle[j]) {
          ok = false;
          break;
        }
      }
      if (ok) return true;
    }
    return false;
  };
  const closeTx = sentTxBytes[sentTxBytes.length - 2];
  const sweepTx = sentTxBytes[sentTxBytes.length - 1];
  assert.equal(containsBytes(closeTx, bh2Bytes), true, 'close tx used refreshed blockhash BH2');
  assert.equal(containsBytes(sweepTx, bh2Bytes), true, 'sweep tx must also use refreshed blockhash BH2');
  assert.equal(containsBytes(sweepTx, bh0Bytes), false, 'sweep tx must not reuse stale initial blockhash BH0');
});
