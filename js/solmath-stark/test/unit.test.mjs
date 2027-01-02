import assert from 'node:assert/strict';
import test from 'node:test';
import {
  AIR_HEADER_BYTES,
  AIR_MAGIC,
  CHUNK_BYTES,
  DEFAULT_SESSION_FEE_MARGIN_LAMPORTS,
  DEVNET_PROGRAMS,
  ERR_CPI_BASE,
  EphemeralSessionKey,
  InvalidCircuitError,
  NotRegisteredError,
  ProofRejectedError,
  ProveGuardError,
  RECORD_BYTES,
  RESULT_BYTES,
  ReturnDataError,
  SOURCE_ACCOUNT,
  SOURCE_FIB,
  SOURCE_INLINE,
  STATE_REGISTERED,
  TAG_CALLER_CHECK,
  TAG_REGISTER_AIR,
  TAG_UPLOAD_CLOSE,
  TAG_UPLOAD_WRITE,
  TAG_VERIFY,
  UnsatisfiedTraceError,
  UploadIntegrityError,
  WalletError,
  buildVerifyInstruction,
  callerCheckInstruction,
  computeSessionFunding,
  createSolmathStark,
  createEphemeralKeyProtector,
  createKeypairFeeSponsor,
  createKeypairSigner,
  createMemorySessionStore,
  createSignatureWatcher,
  createWalletSignatureKeyProtector,
  deriveAirPda,
  deriveCreateWithSeedAddress,
  deriveWsUrl,
  expectedReturnData,
  fromWalletStandard,
  generateTestSigner,
  mapProgramError,
  parseReturnData,
  registerAirInstruction,
  sha256,
  stagingSeed,
  systemTransferInstruction,
  toHex,
  uploadCloseInstruction,
  uploadWriteInstruction,
} from '../dist/index.js';

const DUMMY_RPC = {
  async getLatestBlockhash() {
    return { blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 1000n };
  },
  async getAccountInfo() {
    return null;
  },
  async getMinimumBalanceForRentExemption(len) {
    return 890_880n + 6_960n * BigInt(len);
  },
  async simulateTransaction() {
    return { err: null, logs: [], unitsConsumed: 1000n, returnData: null };
  },
  async sendTransaction() {
    return '1111111111111111111111111111111111111111111111111111111111111111';
  },
  async getSignatureStatuses(sigs) {
    return sigs.map(() => ({ slot: 1n, confirmations: 1, err: null, confirmationStatus: 'confirmed' }));
  },
  async getTransaction() {
    return null;
  },
};

test('WASM demo circuits, inspectCircuit, checkTrace, encodeTrace, and fixed-seed parity', async () => {
  const stark = createSolmathStark({ rpc: DUMMY_RPC, cluster: 'devnet' });
  try {
    const fibDesc = await stark.demo.circuit('fib', 10, 13, 21);
    const id = await stark.airId(fibDesc);
    assert.equal(id.length, 32);

    const info = await stark.inspectCircuit(fibDesc, 12);
    assert.equal(info.airId, toHex(id));
    assert.equal(info.logRows, 10);
    assert.equal(info.logBlowup, 13);
    assert.equal(info.queries, 21);
    assert.equal(info.register, 'ok');
    assert.equal(info.proofBytes, 58_796);
    assert.ok(info.verifyCeiling > 500_000 && info.verifyCeiling < 700_000);

    const { trace, publicInputs } = await stark.demo.fibWitness(10, 2, 3);
    const chk = await stark.checkTrace(fibDesc, trace, publicInputs);
    assert.equal(chk.ok, true);

    // Wrong public input fails checkTrace quickly with Unsatisfied constraint info.
    const badPub = new Uint8Array(publicInputs);
    badPub[8] ^= 1;
    const badChk = await stark.checkTrace(fibDesc, trace, badPub);
    assert.equal(badChk.ok, false);
    assert.equal(badChk.code, 'Prove:Unsatisfied');

    // Proving with wrong public inputs throws typed UnsatisfiedTraceError.
    await assert.rejects(
      () => stark.prove(fibDesc, trace, badPub),
      (err) => err instanceof UnsatisfiedTraceError && err.code === 'Prove:Unsatisfied',
    );

    // Fixed-seed proof matches native Rust prover byte for byte.
    const seed = new Uint8Array(32).fill(7);
    const proof = await stark.prove(fibDesc, trace, publicInputs, { seed });
    assert.equal(proof.length, 58_796);
    assert.equal(
      toHex(await sha256(proof)),
      '36535a679f049dbec6386934127b72bfb444a76ea172ff63d0669c593e58f863',
    );
    assert.equal(await stark.verifyLocally(fibDesc, publicInputs, proof), true);
    assert.equal(await stark.verifyLocally(fibDesc, badPub, proof), false);

    // encodeTrace works with raw column arrays (Fibonacci n=10: a_{i+1}=b_i, b_{i+1}=a_i+b_i mod M31).
    const rows = 1 << 10;
    const P = 0x7fffffff;
    const colA = new Uint32Array(rows);
    const colB = new Uint32Array(rows);
    colA[0] = 2;
    colB[0] = 3;
    for (let i = 1; i < rows; i++) {
      colA[i] = colB[i - 1];
      colB[i] = (colA[i - 1] + colB[i - 1]) % P;
    }
    const encoded = await stark.encodeTrace({ logRows: 10, baseColumns: [colA, colB] });
    const chkRaw = await stark.checkTrace(fibDesc, encoded, publicInputs);
    assert.equal(chkRaw.ok, true);
  } finally {
    stark.dispose();
  }
});

test('estimate() computes exact tx counts, rent (refundable vs not), fees, and wallet prompts', async () => {
  const stark = createSolmathStark({ rpc: DUMMY_RPC, cluster: 'devnet' });
  try {
    const fibDesc = await stark.demo.circuit('fib', 10, 13, 21);
    const est = await stark.estimate(fibDesc, undefined, { publicInputLength: 12 });
    assert.equal(est.proofBytes, 58_796);
    assert.equal(est.transactions.uploadChunks, Math.ceil(58_796 / CHUNK_BYTES)); // 62
    assert.equal(est.transactions.totalForProveAndVerify, 65); // create + 62 writes + verify + close
    assert.equal(est.walletPrompts.sessionMode, 1);
    assert.equal(est.walletPrompts.withBatchSign, 1);
    assert.equal(est.walletPrompts.withoutBatchSign, 65);
    assert.ok(est.sessionFunding);
    assert.equal(est.sessionFunding.feeMarginLamports, DEFAULT_SESSION_FEE_MARGIN_LAMPORTS);
    assert.ok(est.sessionFunding.fundingLamports > est.rentLamports.proofStagingRefundable);
    assert.ok(est.rentLamports.proofStagingRefundable > 400_000_000n);
    assert.ok(est.rentLamports.airAccountNonRefundable > 3_000_000n);
    assert.equal(est.rentLamports.totalRefundable, est.rentLamports.proofStagingRefundable);
    assert.ok(est.expectedSeconds.proveSingleThread > 5);
    assert.ok(est.expectedSeconds.total > est.expectedSeconds.proveSingleThread);
  } finally {
    stark.dispose();
  }
});

test('Wallet Standard adapter supports 1-prompt batch sign and single-sign fallback', async () => {
  const kp = await generateTestSigner();
  let calls = 0;
  let lastBatchLen = 0;
  const mockWallet = {
    name: 'MockWallet',
    accounts: [{ address: kp.address, publicKey: new Uint8Array(32), chains: ['solana:devnet'], features: ['solana:signTransaction'] }],
    features: {
      'solana:signTransaction': {
        version: '1.0.0',
        supportedTransactionVersions: ['legacy', 0],
        async signTransaction(...inputs) {
          calls++;
          lastBatchLen = inputs.length;
          return inputs.map((i) => ({ signedTransaction: new Uint8Array(i.transaction) }));
        },
      },
    },
  };

  // Batch mode -> 1 call for 5 txs
  const batchSigner = fromWalletStandard(mockWallet, undefined, { cluster: 'devnet', batchSign: true });
  assert.equal(batchSigner.supportsBatchSign, true);
  const out = await batchSigner.signAllTransactions([
    new Uint8Array(80),
    new Uint8Array(80),
    new Uint8Array(80),
    new Uint8Array(80),
    new Uint8Array(80),
  ]);
  assert.equal(out.length, 5);
  assert.equal(calls, 1);
  assert.equal(lastBatchLen, 5);

  // Single-sign mode -> no signAllTransactions
  const singleSigner = fromWalletStandard(mockWallet, undefined, { cluster: 'devnet', batchSign: false });
  assert.equal(singleSigner.supportsBatchSign, false);
  assert.equal(singleSigner.signAllTransactions, undefined);

  // Missing feature throws WalletError
  assert.throws(
    () => fromWalletStandard({ name: 'BadWallet', accounts: mockWallet.accounts, features: {} }),
    (err) => err instanceof WalletError && err.code === 'WALLET_UNSUPPORTED',
  );
});

test('createKeypairSigner validates key lengths and signs consistently', async () => {
  const seed = new Uint8Array(32).fill(42);
  const s1 = await createKeypairSigner(seed);
  const s2 = await createKeypairSigner(seed);
  assert.equal(s1.address, s2.address);
  await assert.rejects(() => createKeypairSigner(new Uint8Array(16)), WalletError);
});

test('PDA derivation, createWithSeed, return data parsing, verifyInstruction, and typed errors', async () => {
  const stark = createSolmathStark({ rpc: DUMMY_RPC, cluster: 'devnet' });
  try {
    const fibDesc = await stark.demo.circuit('fib', 10, 13, 21);
    const id = await stark.airId(fibDesc);
    const { address: airAddr, bump } = await deriveAirPda(DEVNET_PROGRAMS.verifier, id);
    assert.ok(typeof airAddr === 'string' && airAddr.length >= 32);
    assert.ok(bump >= 0 && bump <= 255);

    const kp = await generateTestSigner();
    const { seed } = await stagingSeed('p', new Uint8Array([1, 2, 3]));
    assert.equal(seed.length, 12);
    assert.equal(seed[0], 'p');
    const stagedAddr = await deriveCreateWithSeedAddress(kp.address, seed, DEVNET_PROGRAMS.upload);
    assert.ok(typeof stagedAddr === 'string' && stagedAddr.length >= 32);

    const pub = new Uint8Array(12);
    const built = await stark.verifyInstruction({
      airId: id,
      proofAccount: stagedAddr,
      publicInputs: pub,
      verifyCeiling: 609_619,
    });
    assert.equal(built.airAddress, airAddr);
    assert.equal(built.verifyInstruction.programAddress, DEVNET_PROGRAMS.verifier);
    assert.equal(built.verifyInstruction.data[0], 0x02);
    assert.equal(built.verifyInstruction.data.length, 13);
    assert.equal(built.computeBudgetInstructions.length, 3);

    const pubHash = await sha256(pub);
    const rawRes = expectedReturnData(id, pubHash);
    assert.equal(rawRes.length, RESULT_BYTES);
    const parsed = parseReturnData(DEVNET_PROGRAMS.verifier, rawRes);
    assert.ok(parsed);
    assert.equal(parsed.magic, 'ASTKRES1');
    assert.equal(parsed.airIdHex, toHex(id));
    assert.equal(parsed.publicHashHex, toHex(pubHash));
    assert.equal(parsed.verdict, 1);

    // Typed error mapping + DiagnosticsProvider explanation
    const e1 = mapProgramError({ InstructionError: [2, { Custom: 0x204 }] }, 'verify', [], {
      ok: false,
      stage: 'merkle',
      cause: 'C1 Merkle opening failed',
      where: 'query 3',
    });
    assert.ok(e1 instanceof ProofRejectedError);
    assert.equal(e1.code, 'Verify:Merkle');
    assert.match(e1.message, /C1 Merkle opening failed/);
    assert.equal(e1.explanation?.stage, 'merkle');

    const e2 = mapProgramError({ InstructionError: [0, { Custom: 0x100 + 24 }] }, 'register');
    assert.ok(e2 instanceof InvalidCircuitError);
    assert.equal(e2.code, 'Register:Security');

    const e3 = mapProgramError({ InstructionError: [0, { Custom: 0x13 }] }, 'verify');
    assert.ok(e3 instanceof NotRegisteredError);

    const e4 = mapProgramError({ InstructionError: [0, { Custom: ERR_CPI_BASE + 4 }] }, 'verify');
    assert.ok(e4 instanceof ReturnDataError);
    assert.equal(e4.code, 'Cpi:WrongAir');
    const e5 = mapProgramError({ InstructionError: [0, { Custom: ERR_CPI_BASE + 5 }] }, 'verify');
    assert.ok(e5 instanceof ReturnDataError);
    assert.equal(e5.code, 'Cpi:WrongPublicInput');
  } finally {
    stark.dispose();
  }
});

test('Wire-format instructions match solmath-stark-client and solmath-stark-cpi', async () => {
  assert.equal(ERR_CPI_BASE, 0x5354_4b00);
  const kp = await generateTestSigner();
  const airId = new Uint8Array(32).fill(0xab);
  const { address: airAccount } = await deriveAirPda(DEVNET_PROGRAMS.verifier, airId);
  const proofAccount = await deriveCreateWithSeedAddress(kp.address, 'p0123456789a', DEVNET_PROGRAMS.upload);
  const recordAccount = await deriveCreateWithSeedAddress(kp.address, 'aspis-stark-record', DEVNET_PROGRAMS.caller);

  const regIx = registerAirInstruction({
    verifierProgram: DEVNET_PROGRAMS.verifier,
    payer: kp.address,
    airAccount,
    descriptionAccount: proofAccount,
  });
  assert.deepEqual([...regIx.data], [TAG_REGISTER_AIR]);
  assert.equal(regIx.accounts.length, 4);

  const verIx = buildVerifyInstruction({
    verifierProgram: DEVNET_PROGRAMS.verifier,
    airAccount,
    proofAccount,
    publicInputs: new Uint8Array([5, 6]),
  });
  assert.deepEqual([...verIx.data], [TAG_VERIFY, 5, 6]);
  assert.equal(verIx.accounts.length, 2);

  const writeIx = uploadWriteInstruction({
    uploadProgram: DEVNET_PROGRAMS.upload,
    targetAccount: proofAccount,
    payer: kp.address,
    seed: 'p0123456789a',
    offset: 960,
    chunk: new Uint8Array([9, 8]),
  });
  assert.equal(writeIx.data[0], TAG_UPLOAD_WRITE);
  assert.equal(writeIx.data[1], 12);
  assert.equal(new DataView(writeIx.data.buffer, writeIx.data.byteOffset + 14, 4).getUint32(0, true), 960);
  assert.deepEqual([...writeIx.data.subarray(18)], [9, 8]);

  const closeIx = uploadCloseInstruction({
    uploadProgram: DEVNET_PROGRAMS.upload,
    targetAccount: proofAccount,
    payer: kp.address,
    seed: 'p0123456789a',
  });
  assert.equal(closeIx.data[0], TAG_UPLOAD_CLOSE);
  assert.equal(closeIx.data[1], 12);
  assert.equal(closeIx.data.length, 14);

  const inlineCheck = callerCheckInstruction({
    programs: DEVNET_PROGRAMS,
    airId,
    airAccount,
    proofAccount,
    recordAccount,
    authority: kp.address,
    publicSource: { kind: 'inline', bytes: new Uint8Array([1, 2, 3]) },
  });
  assert.equal(inlineCheck.data[0], TAG_CALLER_CHECK);
  assert.equal(inlineCheck.data[33], SOURCE_INLINE);
  assert.deepEqual([...inlineCheck.data.subarray(34)], [1, 2, 3]);
  assert.equal(inlineCheck.accounts.length, 5);

  const acctCheck = callerCheckInstruction({
    programs: DEVNET_PROGRAMS,
    airId,
    airAccount,
    proofAccount,
    recordAccount,
    authority: kp.address,
    publicSource: { kind: 'account', address: proofAccount },
  });
  assert.equal(acctCheck.data[33], SOURCE_ACCOUNT);
  assert.equal(acctCheck.data.length, 34);
  assert.equal(acctCheck.accounts.length, 6);

  const fibCheck = callerCheckInstruction({
    programs: DEVNET_PROGRAMS,
    airId,
    airAccount,
    proofAccount,
    recordAccount,
    authority: kp.address,
    publicSource: { kind: 'fib', bytes: new Uint8Array(12) },
  });
  assert.equal(fibCheck.data[33], SOURCE_FIB);
  assert.equal(fibCheck.data.length, 46);
});

test('Error classes export correctly', () => {
  const err = new UploadIntegrityError('tampered', [3], { firstDiffOffset: 3000 });
  assert.deepEqual(err.differingChunks, [3]);
  assert.equal(err.firstDiffOffset, 3000);
  assert.equal(RECORD_BYTES, 105);
});

test('EphemeralSessionKey: secret redaction, zeroization, AES-GCM wallet-sig & ephemeral recovery, and funding math', async () => {
  const owner = await generateTestSigner({ supportsBatchSign: false });
  const session = await EphemeralSessionKey.generate();

  // Secret never leaks through JSON serialization or String conversion.
  const jsonText = JSON.stringify(session);
  assert.match(jsonText, /REDACTED/);
  assert.match(String(session), /REDACTED/);
  assert.equal(Object.keys(session).includes('seed'), false);

  // 1. Wallet-signature AES-256-GCM wrap & unwrap (across two separate protector instances simulating reload).
  const store = createMemorySessionStore();
  const p1 = createWalletSignatureKeyProtector(owner);
  const env = await session.wrap(p1, owner.address);
  assert.equal(env.kdf, 'wallet-signature-aes-gcm');
  await store.save({
    version: 1,
    sessionAddress: session.address,
    ownerAddress: owner.address,
    airIdHex: '00'.repeat(32),
    proofSeed: 'p0123456789a',
    proofAccount: session.address,
    proofLength: 58_796,
    proofSha256Hex: '11'.repeat(32),
    createdAt: Date.now(),
    envelope: env,
  });

  // Fresh protector instance (simulating page reload with no in-memory key cache).
  const p2 = createWalletSignatureKeyProtector(owner);
  const loaded = await store.load(session.address);
  assert.ok(loaded);
  const recoveredSeed = await p2.unwrap(loaded.envelope, {
    ownerAddress: owner.address,
    sessionAddress: session.address,
  });
  const restored = await EphemeralSessionKey.fromSeed(recoveredSeed);
  recoveredSeed.fill(0);
  assert.equal(restored.address, session.address);

  // Tampered AAD (wrong owner) or tampered ciphertext fails AES-GCM authentication.
  const otherOwner = await generateTestSigner();
  const pOther = createWalletSignatureKeyProtector(otherOwner);
  await assert.rejects(
    () =>
      pOther.unwrap(loaded.envelope, {
        ownerAddress: otherOwner.address,
        sessionAddress: session.address,
      }),
    (e) => e instanceof WalletError && e.code === 'SESSION_DECRYPT_FAILED',
  );

  // 2. Ephemeral non-extractable AES-256-GCM protector round-trip + cleanup.
  const ephProtector = createEphemeralKeyProtector();
  const env2 = await session.wrap(ephProtector, owner.address);
  const seed2 = await ephProtector.unwrap(env2, { ownerAddress: owner.address, sessionAddress: session.address });
  assert.equal((await EphemeralSessionKey.fromSeed(seed2)).address, session.address);
  seed2.fill(0);
  await ephProtector.cleanup(env2.keyId);
  await assert.rejects(
    () => ephProtector.unwrap(env2, { ownerAddress: owner.address, sessionAddress: session.address }),
    (e) => e instanceof WalletError && e.code === 'SESSION_KEY_MISSING',
  );

  // 3. Zeroize prevents re-wrapping.
  session.zeroize();
  restored.zeroize();
  assert.equal(session.isZeroized, true);
  await assert.rejects(() => session.wrap(p1, owner.address), WalletError);

  // 4. Exact funding calculation includes staging rent, session fees, fee margin, and 0-byte rent floor.
  const plan = computeSessionFunding({
    proofRentLamports: 151_729_300n,
    pubRentLamports: 0n,
    rentFloorLamports: 329_600n,
    needCreate: true,
    writeCount: 54,
    closeAfterVerify: true,
    verifyComputeLimit: 619_619,
    priorityFeeMicroLamports: 0n,
  });
  // 1 create + 54 writes + 1 verify + 1 close + 1 sweep = 58 txs * 5000 = 290,000 lamports
  assert.equal(plan.sessionTxCount, 58);
  assert.equal(plan.estimatedSessionFeesLamports, 290_000n);
  assert.equal(
    plan.fundingLamports,
    151_729_300n + 290_000n + DEFAULT_SESSION_FEE_MARGIN_LAMPORTS + 329_600n,
  );

  // 5. System transfer instruction wire format (tag 2 u32 LE + lamports u64 LE).
  const xfer = systemTransferInstruction({ from: owner.address, to: session.address, lamports: 123_456n });
  assert.equal(xfer.data.length, 12);
  assert.equal(new DataView(xfer.data.buffer, xfer.data.byteOffset, 4).getUint32(0, true), 2);
  assert.equal(new DataView(xfer.data.buffer, xfer.data.byteOffset + 4, 8).getBigUint64(0, true), 123_456n);
  assert.equal(xfer.accounts.length, 2);
});

test('WebSocket URL derivation and graceful fallback when endpoint has no WS listener', async () => {
  assert.equal(deriveWsUrl('https://api.devnet.solana.com/'), 'wss://api.devnet.solana.com/');
  assert.equal(deriveWsUrl('http://127.0.0.1:18999'), 'ws://127.0.0.1:18999/');
  assert.equal(deriveWsUrl('not-a-url'), undefined);

  // Connecting to an unbound local port degrades cleanly without throwing.
  const watcher = createSignatureWatcher('ws://127.0.0.1:1/', 'confirmed');
  const ok = await watcher.connect(300);
  assert.equal(ok, false);
  assert.equal(watcher.connected, false);
  watcher.close();
});

test('WASM templates (allowlist, claim, preimage, rangeCheck), crypto helpers, and diagnostics', async () => {
  const client = createSolmathStark({ rpc: 'http://127.0.0.1:8899', cluster: 'devnet' });
  try {
    // 1. Public-input packing & 32-byte encoding.
    const pubkeyBytes = new Uint8Array(32).fill(0x42);
    const enc9 = await client.templates.encodeBytes32(pubkeyBytes);
    assert.equal(enc9.length, 9);
    const packed = await client.templates.packPublicInputs(enc9);
    assert.equal(packed.length, 36);

    // 2. Merkle leaf, Merkle proof, nullifier, and commitment helpers.
    const secrets = [0, 1, 2, 3].map((i) => Array.from({ length: 10 }, (_, j) => 1000 * i + j + 7));
    const leaves = await Promise.all(secrets.map((s) => client.templates.merkleLeaf(s)));
    const mp = await client.templates.merkleProof(leaves, 20, 2);
    assert.equal(mp.root.length, 10);
    assert.equal(mp.siblings.length, 20);
    const nf1 = await client.templates.deriveNullifier(secrets[2], 1);
    const nf2 = await client.templates.deriveNullifier(secrets[2], 2);
    assert.equal(nf1.length, 10);
    assert.notDeepEqual(nf1, nf2);
    const blinding = Array.from({ length: 10 }, (_, i) => 5000 + i * 29);
    const cm = await client.templates.deriveCommitment(250_000, blinding);
    assert.equal(cm.length, 10);

    // 3. Compile all 4 default (masked=true) templates and verify ceilings <= 1,390,000.
    const al = await client.templates.allowlist.compile();
    assert.equal(al.report.masked, true);
    assert.equal(al.report.rows, 1024);
    assert.ok(al.report.verifyCeilingCu <= 1_390_000, `allowlist ceiling ${al.report.verifyCeilingCu}`);
    const alWit = await client.templates.allowlist.witness(undefined, {
      secret: secrets[2],
      index: 2,
      leaves,
      boundBytes: pubkeyBytes,
    });
    assert.equal(alWit.publicInputs.length, (10 + 9) * 4);
    assert.deepEqual(alWit.root, mp.root);
    assert.equal(alWit.bound.length, 9);
    assert.equal((await client.checkTrace(al.description, alWit.trace, alWit.publicInputs)).ok, true);

    const cl = await client.templates.claim.compile();
    assert.equal(cl.report.masked, true);
    assert.equal(cl.report.rows, 1024);
    assert.ok(cl.report.verifyCeilingCu <= 1_390_000, `claim ceiling ${cl.report.verifyCeilingCu}`);
    const clWit = await client.templates.claim.witness(undefined, {
      secret: secrets[2],
      index: 2,
      leaves,
      boundBytes: pubkeyBytes,
    });
    assert.equal(clWit.publicInputs.length, (10 + 10 + 9) * 4);
    assert.deepEqual(clWit.nullifier, nf1);
    assert.equal((await client.checkTrace(cl.description, clWit.trace, clWit.publicInputs)).ok, true);

    const pr = await client.templates.preimage.compile();
    assert.equal(pr.report.masked, true);
    assert.equal(pr.report.rows, 1024);
    assert.ok(pr.report.verifyCeilingCu <= 1_390_000, `preimage ceiling ${pr.report.verifyCeilingCu}`);
    const msg = Array.from({ length: 10 }, (_, i) => 31337 + i * 19);
    const prWit = await client.templates.preimage.witness(undefined, { preimage: msg, boundBytes: pubkeyBytes });
    assert.equal(prWit.publicInputs.length, (10 + 9) * 4);
    assert.equal(prWit.bound.length, 9);
    assert.equal((await client.checkTrace(pr.description, prWit.trace, prWit.publicInputs)).ok, true);

    const rc = await client.templates.rangeCheck.compile();
    assert.equal(rc.report.masked, true);
    assert.equal(rc.report.rows, 1024);
    assert.ok(rc.report.verifyCeilingCu <= 1_390_000, `rangeCheck ceiling ${rc.report.verifyCeilingCu}`);
    const rcWit = await client.templates.rangeCheck.witness(undefined, {
      value: 250_000,
      blinding,
      min: 100_000,
      max: 500_000,
      boundBytes: pubkeyBytes,
    });
    assert.equal(rcWit.publicInputs.length, (12 + 9) * 4);
    assert.equal(rcWit.bound.length, 9);
    assert.deepEqual(rcWit.commitment, cm);
    assert.equal((await client.checkTrace(rc.description, rcWit.trace, rcWit.publicInputs)).ok, true);
    // Out-of-range witness rejected cleanly.
    await assert.rejects(() =>
      client.templates.rangeCheck.witness(undefined, {
        value: 99_999,
        blinding,
        min: 100_000,
        max: 500_000,
      }),
    );

    // 4. Built-in `solmath-stark-explain` diagnostics on description and proof.
    const descOk = await client.explainDescription(al.description, true);
    assert.equal(descOk.ok, true);
    assert.equal(descOk.consistent, true);
    const descBad = await client.explainDescription(al.description.subarray(0, 16), true);
    assert.equal(descBad.ok, false);
    assert.equal(descBad.stage, 'description');
    assert.ok(descBad.cause && descBad.cause.length > 0);

    // Prove fast unmasked preimage (256 rows) and check explainProof + redirect resistance.
    const prFast = await client.templates.preimage.compile({ masked: false });
    const prFastWit = await client.templates.preimage.witness(
      { masked: false },
      { preimage: msg, boundBytes: pubkeyBytes },
    );
    const proof = await client.prove(prFast.description, prFastWit.trace, prFastWit.publicInputs, {
      seed: new Uint8Array(32).fill(5),
    });
    assert.equal(await client.verifyLocally(prFast.description, prFastWit.publicInputs, proof), true);
    const otherRecipient = new Uint8Array(32).fill(0x99);
    const prFastOther = await client.templates.preimage.witness(
      { masked: false },
      { preimage: msg, boundBytes: otherRecipient },
    );
    assert.equal(await client.verifyLocally(prFast.description, prFastOther.publicInputs, proof), false);
    const proofOk = await client.explainProof(prFast.description, prFastWit.publicInputs, proof);
    assert.equal(proofOk.ok, true);
    assert.equal(proofOk.consistent, true);

    const badProof = new Uint8Array(proof);
    badProof[Math.floor(badProof.length / 2)] ^= 1;
    const proofBad = await client.explainProof(prFast.description, prFastWit.publicInputs, badProof);
    assert.equal(proofBad.ok, false);
    assert.equal(proofBad.consistent, true);
    assert.ok(proofBad.stage && proofBad.cause);
  } finally {
    client.dispose();
  }
});

test('KeypairFeeSponsor test double records calls and enforces policy hooks', async () => {
  const sponsorSigner = await generateTestSigner();
  const userSigner = await generateTestSigner();
  let rejectNext = false;
  const sponsor = createKeypairFeeSponsor(sponsorSigner, {
    beforeSponsor(_ctx, count) {
      if (rejectNext) throw new Error(`Sponsor refused ${count} tx(s)`);
    },
  });
  assert.equal(sponsor.address, sponsorSigner.address);
  assert.equal(sponsor.sponsoredTransactionCount, 0);

  // Use a valid legacy wire tx built with systemTransferInstruction.
  const { buildUnsignedTransaction } = await import('../dist/tx.js');
  const wire = buildUnsignedTransaction({
    feePayer: sponsor.address,
    lifetime: { blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 100n },
    instructions: [systemTransferInstruction({ from: sponsor.address, to: userSigner.address, lamports: 1000n })],
  });
  const ctx = { kind: 'fund', airIdHex: 'aa'.repeat(32), userAddress: userSigner.address };
  const signed = await sponsor.sponsorTransaction(wire, ctx);
  assert.equal(signed.length, wire.length);
  assert.equal(sponsor.sponsoredTransactionCount, 1);
  assert.equal(sponsor.calls.length, 1);
  assert.equal(sponsor.calls[0].kind, 'fund');

  const batch = await sponsor.sponsorAllTransactions([wire, wire], { ...ctx, kind: 'batch' });
  assert.equal(batch.length, 2);
  assert.equal(sponsor.sponsoredTransactionCount, 3);

  rejectNext = true;
  await assert.rejects(() => sponsor.sponsorTransaction(wire, ctx), /Sponsor refused/);
});

test('Masked Guard retry: explicit seed fails once, injected seedSource retries up to 8, unseeded succeeds', async () => {
  const EXPECTED_AIR_ID = 'e6263c17aa5d89f4c4206c2c81a43391ff979265a8974fcb32f6728b26888df5';
  const PASSING_SEED_IDX = 0;
  const FAILING_SEED_INDICES = [8, 35, 52, 54, 87, 90, 98, 113];

  const seedOf = (i) => {
    const s = new Uint8Array(32);
    new DataView(s.buffer).setUint32(0, i, true);
    return s;
  };

  const stark = createSolmathStark({ rpc: DUMMY_RPC, cluster: 'devnet' });
  try {
    // Build masked-fib(8, 4, 16) and patch SEC_PROTOCOL query_blocks=2, query_draws=16
    // to match the deterministic Rust fixture in crates/solmath-stark-prover/tests/fresh_retry.rs.
    const desc = new Uint8Array(await stark.demo.circuit('masked-fib', 8, 4, 16));
    const shapeLen = new DataView(desc.buffer, desc.byteOffset + 16, 4).getUint32(0, true);
    const protoAt = 48 + shapeLen;
    desc[protoAt + 2] = 2; // query_blocks = 2
    desc[protoAt + 3] = 16; // query_draws = 16 (u16 LE)
    desc[protoAt + 4] = 0;

    const airId = await stark.airId(desc);
    assert.equal(toHex(airId), EXPECTED_AIR_ID);
    const info = await stark.inspectCircuit(desc, 12);
    assert.equal(info.masked, true);

    // Witness: 128 active Fib(2, 3) rows + 128 zero padding rows.
    const P = 0x7fffffff;
    const colA = new Uint32Array(256);
    const colB = new Uint32Array(256);
    colA[0] = 2;
    colB[0] = 3;
    for (let i = 1; i < 128; i++) {
      colA[i] = colB[i - 1];
      colB[i] = (colA[i - 1] + colB[i - 1]) % P;
    }
    const trace = await stark.encodeTrace({ logRows: 8, baseColumns: [colA, colB] });
    const publicInputs = new Uint8Array(12);
    const pubView = new DataView(publicInputs.buffer);
    pubView.setUint32(0, 2, true);
    pubView.setUint32(4, 3, true);
    pubView.setUint32(8, colB[127], true);

    assert.equal((await stark.checkTrace(desc, trace, publicInputs)).ok, true);

    // 1. Explicit failing seed keeps one attempt and surfaces the clear Guard error.
    await assert.rejects(
      () => stark.proveWithStats(desc, trace, publicInputs, { seed: seedOf(FAILING_SEED_INDICES[0]), checkFirst: false }),
      (err) =>
        err instanceof ProveGuardError &&
        err.code === 'Prove:Guard' &&
        err.message === 'the self-check failed for this seed; call again with a fresh seed',
    );

    // 2. Injected seedSource: failing seed first, then passing seed -> succeeds with attempts = 2.
    const pair = [seedOf(FAILING_SEED_INDICES[0]), seedOf(PASSING_SEED_IDX)];
    let pairCalls = 0;
    const stats = await stark.proveWithStats(desc, trace, publicInputs, {
      checkFirst: false,
      seedSource: () => pair[pairCalls++],
    });
    assert.equal(pairCalls, 2);
    assert.equal(stats.attempts, 2);
    assert.equal(await stark.verifyLocally(desc, publicInputs, stats.proof), true);

    // `prove()` also accepts `seedSource` and returns the same proof bytes.
    let proveCalls = 0;
    const directProof = await stark.prove(desc, trace, publicInputs, {
      checkFirst: false,
      seedSource: () => pair[proveCalls++],
    });
    assert.equal(proveCalls, 2);
    assert.deepEqual(directProof, stats.proof);

    // 3. Injected seedSource that always fails stops after 8 attempts with ProveGuardError.
    const allFail = [...FAILING_SEED_INDICES.map(seedOf), seedOf(PASSING_SEED_IDX)];
    let failCalls = 0;
    await assert.rejects(
      () =>
        stark.proveWithStats(desc, trace, publicInputs, {
          checkFirst: false,
          seedSource: () => allFail[failCalls++],
        }),
      (err) => err instanceof ProveGuardError && err.code === 'Prove:Guard',
    );
    assert.equal(failCalls, 8);

    // 4. Omitting seed and seedSource uses fresh OS/WebCrypto seeds automatically.
    const autoStats = await stark.proveWithStats(desc, trace, publicInputs);
    assert.ok(autoStats.attempts >= 1 && autoStats.attempts <= 8);
    assert.equal(await stark.verifyLocally(desc, publicInputs, autoStats.proof), true);

    // 5. proveAndVerify forwards seedSource and exposes `attempts` in its result.
    const signer = await generateTestSigner({ supportsBatchSign: true });
    const { address: airAddress } = await deriveAirPda(DEVNET_PROGRAMS.verifier, airId);
    const airHeader = new Uint8Array(AIR_HEADER_BYTES + desc.length);
    airHeader.set(new TextEncoder().encode(AIR_MAGIC), 0);
    airHeader[8] = STATE_REGISTERED;
    const hdrView = new DataView(airHeader.buffer);
    hdrView.setUint32(12, desc.length, true);
    hdrView.setBigUint64(16, 700_000n, true);
    airHeader.set(airId, 32);
    airHeader.set(desc, AIR_HEADER_BYTES);
    const pubHash = await sha256(publicInputs);
    const retBytes = expectedReturnData(airId, pubHash);

    const mockRpc = {
      ...DUMMY_RPC,
      async getAccountInfo(address) {
        if (address === airAddress) {
          return { data: airHeader, owner: DEVNET_PROGRAMS.verifier, lamports: 1_000_000n, executable: false };
        }
        return null;
      },
      async getBalance() {
        return 0n;
      },
      async getTransaction() {
        return {
          slot: 1n,
          err: null,
          fee: 5000n,
          computeUnitsConsumed: 500_000n,
          logs: [],
          returnData: { programId: DEVNET_PROGRAMS.verifier, data: retBytes },
        };
      },
    };
    const mockClient = createSolmathStark({
      rpc: mockRpc,
      cluster: 'devnet',
      useWebSocket: false,
      signingMode: 'wallet-batch',
    });
    try {
      let pavCalls = 0;
      const pav = await mockClient.proveAndVerify({
        circuit: desc,
        inputs: trace,
        publicInputs,
        signer,
        caller: 'direct',
        verifyReadback: false,
        closeAfterVerify: false,
        simulate: false,
        seedSource: () => pair[pavCalls++],
      });
      assert.equal(pav.verified, true);
      assert.equal(pavCalls, 2);
      assert.equal(pav.attempts, 2);
      assert.deepEqual(pav.proof, stats.proof);
    } finally {
      mockClient.dispose();
    }
  } finally {
    stark.dispose();
  }
});
