import {
  DEVNET_PROGRAMS,
  createSolmathStark,
  fromWalletStandard,
  generateTestSigner,
  toHex,
} from '../dist/browser.js';

const STORAGE_KEY = 'aspis-stark-demo-resume-v1';

const $ = (id) => document.getElementById(id);

const circuitKindEl = $('circuit-kind');
const fibA0El = $('fib-a0');
const fibB0El = $('fib-b0');
const fibA0Wrap = $('fib-a0-wrap');
const fibB0Wrap = $('fib-b0-wrap');
const chainSeedWrap = $('chain-seed-wrap');
const chainSeedEl = $('chain-seed');
const clusterEl = $('cluster');
const rpcUrlEl = $('rpc-url');
const signingModeEl = $('signing-mode');
const connectWalletBtn = $('connect-wallet-btn');
const ephemeralWalletBtn = $('ephemeral-wallet-btn');
const walletStatusEl = $('wallet-status');
const runBtn = $('run-btn');
const proveOnlyBtn = $('prove-only-btn');
const resumeBtn = $('resume-btn');
const recoverBtn = $('recover-btn');
const progressBar = $('progress-bar');
const progressLabel = $('progress-label');
const logEl = $('log');
const errorBox = $('error-box');
const resultSection = $('result-section');
const resultKv = $('result-kv');
const resTimingEl = $('res-timing');
const wasmBadge = $('wasm-badge');
const coiBadge = $('coi-badge');

// Support query params (?cluster=localnet&rpc=http://127.0.0.1:18999)
const params = new URLSearchParams(window.location.search);
if (params.get('cluster')) clusterEl.value = params.get('cluster');
if (params.get('rpc')) rpcUrlEl.value = params.get('rpc');
else if (clusterEl.value === 'localnet') rpcUrlEl.value = 'http://127.0.0.1:8899';

let currentClient = null;
let currentSigner = null;
let cachedCircuits = { fib: null, chain: null };
let discoveredWallets = [];

// Wallet Standard discovery (no framework required).
function initWalletStandardDiscovery() {
  const register = (wallet) => {
    if (!wallet || !wallet.features || !wallet.features['solana:signTransaction']) return;
    if (!discoveredWallets.some((w) => w.name === wallet.name)) {
      discoveredWallets.push(wallet);
    }
  };
  const api = { register };
  try {
    window.dispatchEvent(new CustomEvent('wallet-standard:app-ready', { detail: api }));
  } catch {
    // Ignore in restricted environments.
  }
  window.addEventListener('wallet-standard:register-wallet', (event) => {
    if (typeof event.detail === 'function') {
      try {
        event.detail(api);
      } catch {
        // Ignore malformed provider callbacks.
      }
    }
  });
}

function log(line) {
  const ts = new Date().toISOString().slice(11, 23);
  logEl.textContent += `[${ts}] ${line}\n`;
  logEl.scrollTop = logEl.scrollHeight;
}

function showError(err) {
  const msg = err instanceof Error ? err.message : String(err);
  const code = err && typeof err === 'object' && 'code' in err ? `[${err.code}] ` : '';
  errorBox.textContent = `${code}${msg}`;
  errorBox.classList.remove('hidden');
}

function clearError() {
  errorBox.textContent = '';
  errorBox.classList.add('hidden');
}

function setProgress(percent, label) {
  progressBar.style.width = `${Math.max(0, Math.min(100, percent))}%`;
  progressLabel.textContent = label;
}

function makeClient() {
  if (currentClient) currentClient.dispose();
  const cluster = clusterEl.value === 'localnet' ? 'localnet' : 'devnet';
  const rpcUrl = rpcUrlEl.value.trim();
  currentClient = createSolmathStark({
    rpc: rpcUrl,
    cluster,
    programs: DEVNET_PROGRAMS,
    wasm: {
      useWorker: true,
      workerUrl: new URL('../dist/worker.js', import.meta.url),
      wasmJsUrl: new URL('../wasm/web/solmath_stark_wasm.js', import.meta.url),
      wasmBinaryUrl: new URL('../wasm/web/solmath_stark_wasm_bg.wasm', import.meta.url),
    },
  });
  return currentClient;
}

async function getSelectedCircuitAndWitness(client) {
  const kind = circuitKindEl.value === 'chain' ? 'chain' : 'fib';
  if (!cachedCircuits[kind]) {
    cachedCircuits[kind] = await client.demo.circuit(kind, 10, 13, 21);
  }
  const circuit = cachedCircuits[kind];
  if (kind === 'fib') {
    const a0 = Number(fibA0El.value) >>> 0;
    const b0 = Number(fibB0El.value) >>> 0;
    const { trace, publicInputs } = await client.demo.fibWitness(10, a0, b0);
    return { kind, circuit, trace, publicInputs };
  }
  const base = Number(chainSeedEl.value) >>> 0;
  const init = Uint32Array.from({ length: 24 }, (_, i) => base + 17 * i);
  const { trace, publicInputs } = await client.demo.chainWitness(10, init);
  return { kind, circuit, trace, publicInputs };
}

function formatSol(lamports) {
  return `${(Number(lamports) / 1e9).toFixed(4)} SOL`;
}

async function refreshEstimate() {
  try {
    const client = currentClient || makeClient();
    const kind = circuitKindEl.value === 'chain' ? 'chain' : 'fib';
    if (!cachedCircuits[kind]) {
      cachedCircuits[kind] = await client.demo.circuit(kind, 10, 13, 21);
    }
    const pubLen = kind === 'fib' ? 12 : 192;
    const est = await client.estimate(cachedCircuits[kind], undefined, { publicInputLength: pubLen });
    $('est-proof').textContent = `${est.proofBytes.toLocaleString()} B (${est.transactions.uploadChunks} chunks)`;
    $('est-txs').textContent = `${est.transactions.totalForProveAndVerify} txs`;
    $('est-cu').textContent = `${est.computeUnits.verifyCeiling.toLocaleString()} CU`;
    $('est-rent').textContent = `${formatSol(est.rentLamports.totalRefundable)} (refunded)`;
    $('est-prompts').textContent =
      signingModeEl.value === 'session'
        ? `${est.walletPrompts.sessionMode} (every wallet, session key)`
        : `${est.walletPrompts.withBatchSign} (batch) / ${est.walletPrompts.withoutBatchSign} (single)`;
    $('est-time').textContent = `~${est.expectedSeconds.total} s`;
    wasmBadge.textContent = 'WASM: ready (Worker)';
    wasmBadge.classList.add('ok');
  } catch (err) {
    wasmBadge.textContent = 'WASM: error';
    showError(err);
  }
}

function explorerUrl(sig) {
  if (clusterEl.value === 'devnet') {
    return `https://explorer.solana.com/tx/${sig}?cluster=devnet`;
  }
  const encoded = encodeURIComponent(rpcUrlEl.value.trim());
  return `https://explorer.solana.com/tx/${sig}?cluster=custom&customUrl=${encoded}`;
}

function renderResult(res) {
  resultSection.classList.remove('hidden');
  resTimingEl.textContent = `${(res.timings.totalMs / 1000).toFixed(2)} s total`;
  const rows = [
    ['AIR ID', res.airIdHex],
    ['Public Input SHA-256', res.publicHashHex],
    ['Return Data', `${res.returnData.magic} (verdict=${res.returnData.verdict}, 73 bytes)`],
    ['Compute Units', res.computeUnits != null ? `${Number(res.computeUnits).toLocaleString()} CU` : '—'],
    ['Rent Refunded', formatSol(res.rentRefundedLamports)],
    ['Wallet Prompts', `${res.counts.walletPrompts} (for ${res.counts.totalTransactions} transactions)`],
    [
      'Timings',
      `prove ${(res.timings.proveMs / 1000).toFixed(2)}s · upload ${(res.timings.uploadMs / 1000).toFixed(2)}s · verify ${(res.timings.verifyMs / 1000).toFixed(2)}s`,
    ],
    [
      'Verify Transaction',
      `<a href="${explorerUrl(res.signatures.verify)}" target="_blank" rel="noreferrer">${res.signatures.verify}</a>`,
    ],
  ];
  if (res.signatures.close) {
    rows.push([
      'Rent Refund Tx',
      `<a href="${explorerUrl(res.signatures.close)}" target="_blank" rel="noreferrer">${res.signatures.close}</a>`,
    ]);
  }
  if (res.signatures.sweep) {
    rows.push([
      'Session Sweep Tx',
      `<a href="${explorerUrl(res.signatures.sweep)}" target="_blank" rel="noreferrer">${res.signatures.sweep}</a> (${formatSol(res.sessionSweptLamports ?? 0n)} returned)`,
    ]);
  }
  resultKv.innerHTML = rows.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join('');
}

async function airdropIfNeeded(address) {
  const rpcUrl = rpcUrlEl.value.trim();
  const lamports = clusterEl.value === 'devnet' ? 500_000_000 : 5_000_000_000;
  const res = await fetch(rpcUrl, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'requestAirdrop', params: [address, lamports] }),
  });
  const body = await res.json();
  if (body.error) {
    throw new Error(`Airdrop failed: ${body.error.message || JSON.stringify(body.error)}`);
  }
  const sig = body.result;
  for (let i = 0; i < 60; i++) {
    const stRes = await fetch(rpcUrl, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getSignatureStatuses', params: [[sig]] }),
    });
    const st = await stRes.json();
    const cs = st?.result?.value?.[0]?.confirmationStatus;
    if (cs === 'confirmed' || cs === 'finalized') return sig;
    await new Promise((r) => setTimeout(r, 250));
  }
  throw new Error('Airdrop confirmation timed out');
}

connectWalletBtn.addEventListener('click', async () => {
  clearError();
  try {
    if (discoveredWallets.length === 0) {
      throw new Error(
        'No Wallet Standard Solana wallet detected in this browser. Install Phantom, Solflare, or Backpack, or use "Use Ephemeral Test Keypair".',
      );
    }
    const wallet = discoveredWallets[0];
    if (wallet.features['standard:connect']) {
      await wallet.features['standard:connect'].connect();
    }
    currentSigner = fromWalletStandard(wallet, undefined, {
      cluster: clusterEl.value === 'localnet' ? 'localnet' : 'devnet',
    });
    walletStatusEl.textContent = `${wallet.name}: ${currentSigner.address.slice(0, 6)}…${currentSigner.address.slice(-4)}`;
    walletStatusEl.classList.add('ok');
    runBtn.disabled = false;
    log(`Connected Wallet Standard provider "${wallet.name}" (${currentSigner.address}).`);
  } catch (err) {
    showError(err);
  }
});

ephemeralWalletBtn.addEventListener('click', async () => {
  clearError();
  ephemeralWalletBtn.disabled = true;
  try {
    currentSigner = await generateTestSigner();
    walletStatusEl.textContent = `Keypair: ${currentSigner.address.slice(0, 6)}…${currentSigner.address.slice(-4)} (airdropping…)`;
    log(`Generated ephemeral test keypair ${currentSigner.address}; requesting airdrop…`);
    await airdropIfNeeded(currentSigner.address);
    walletStatusEl.textContent = `Keypair: ${currentSigner.address.slice(0, 6)}…${currentSigner.address.slice(-4)}`;
    walletStatusEl.classList.add('ok');
    runBtn.disabled = false;
    log('Airdrop confirmed.');
  } catch (err) {
    showError(err);
  } finally {
    ephemeralWalletBtn.disabled = false;
  }
});

circuitKindEl.addEventListener('change', () => {
  const isChain = circuitKindEl.value === 'chain';
  fibA0Wrap.classList.toggle('hidden', isChain);
  fibB0Wrap.classList.toggle('hidden', isChain);
  chainSeedWrap.classList.toggle('hidden', !isChain);
  refreshEstimate();
});

clusterEl.addEventListener('change', () => {
  rpcUrlEl.value = clusterEl.value === 'localnet' ? 'http://127.0.0.1:8899' : 'https://api.devnet.solana.com';
  makeClient();
  refreshEstimate();
});

rpcUrlEl.addEventListener('change', () => {
  makeClient();
});

signingModeEl.addEventListener('change', () => {
  refreshEstimate();
});

proveOnlyBtn.addEventListener('click', async () => {
  clearError();
  resultSection.classList.add('hidden');
  proveOnlyBtn.disabled = true;
  runBtn.disabled = true;
  logEl.textContent = '';
  try {
    const client = currentClient || makeClient();
    const { kind, circuit, trace, publicInputs } = await getSelectedCircuitAndWitness(client);
    log(`Starting local Web Worker proof for ${kind} (n=10)…`);
    setProgress(15, 'Proving in Web Worker…');
    const stats = await client.proveWithStats(circuit, trace, publicInputs, {
      onProgress: (ev) => {
        log(`[${ev.phase}] ${ev.message}`);
        if (ev.phase === 'verifying-local') setProgress(85, ev.message);
      },
    });
    setProgress(100, `Proved & verified locally in ${(stats.proveMs / 1000).toFixed(2)} s`);
    log(
      `Local proof OK: ${stats.proof.length} bytes, prove ${(stats.proveMs / 1000).toFixed(2)} s, local verify ${stats.verifyLocalMs.toFixed(1)} ms, WASM memory ${(stats.memoryBytes / (1024 * 1024)).toFixed(1)} MiB, sha256 ${stats.proofSha256Hex}`,
    );
    window.__lastLocalProof = {
      ok: true,
      proofBytes: stats.proof.length,
      proveMs: stats.proveMs,
      verifyLocalMs: stats.verifyLocalMs,
      memoryBytes: stats.memoryBytes,
      sha256: stats.proofSha256Hex,
      airId: stats.airIdHex,
    };
  } catch (err) {
    setProgress(0, 'Failed.');
    showError(err);
    window.__lastLocalProof = { ok: false, error: String(err) };
  } finally {
    proveOnlyBtn.disabled = false;
    runBtn.disabled = !currentSigner;
  }
});

async function runFullFlow(resumeHandle = undefined) {
  clearError();
  resultSection.classList.add('hidden');
  runBtn.disabled = true;
  proveOnlyBtn.disabled = true;
  logEl.textContent = '';
  try {
    const client = makeClient();
    const { kind, circuit, trace, publicInputs } = await getSelectedCircuitAndWitness(client);
    log(`Preparing ${kind} (n=10) on ${clusterEl.value} (${rpcUrlEl.value.trim()})…`);

    // Auto-register if needed (idempotent).
    const status = await client.airStatus(await client.airId(circuit));
    if (status.status !== 'registered') {
      log('Circuit not yet registered on this cluster; registering once…');
      setProgress(5, 'Registering circuit on chain…');
      const reg = await client.registerCircuit(circuit, currentSigner, {
        onProgress: (ev) => log(`[register:${ev.phase}] ${ev.message}`),
      });
      log(`Registered AIR ${reg.airIdHex.slice(0, 12)}… at ${reg.airAddress} (ceiling ${reg.verifyCeiling} CU).`);
    }

    const res = await client.proveAndVerify({
      circuit,
      inputs: trace,
      publicInputs,
      signer: currentSigner,
      signingMode: signingModeEl.value === 'wallet-batch' ? 'wallet-batch' : 'session',
      caller: 'example',
      resume: resumeHandle,
      onHandle: (h) => {
        try {
          if (h.stage === 'closed' || h.stage === 'swept') localStorage.removeItem(STORAGE_KEY);
          else localStorage.setItem(STORAGE_KEY, JSON.stringify(h));
        } catch {
          // Ignore storage quota issues.
        }
      },
      onProgress: (ev) => {
        log(`[${ev.phase}] ${ev.message}`);
        if (ev.phase === 'proving') setProgress(20, ev.message);
        else if (ev.phase === 'signing') setProgress(42, ev.message);
        else if (ev.phase === 'funding') setProgress(47, ev.message);
        else if (ev.phase === 'creating-account') setProgress(52, ev.message);
        else if (ev.phase === 'uploading' && ev.total) {
          const pct = 52 + Math.round((ev.completed / ev.total) * 33);
          setProgress(pct, ev.message);
        } else if (ev.phase === 'verifying-upload') setProgress(87, ev.message);
        else if (ev.phase === 'verifying-onchain') setProgress(91, ev.message);
        else if (ev.phase === 'closing') setProgress(95, ev.message);
        else if (ev.phase === 'sweeping') setProgress(98, ev.message);
        else if (ev.phase === 'done') setProgress(100, ev.message);
      },
    });
    renderResult(res);
    resumeBtn.classList.add('hidden');
    recoverBtn.classList.add('hidden');
    window.__lastVerifyResult = {
      verified: res.verified,
      signingMode: res.signingMode,
      sessionAddress: res.sessionAddress ?? null,
      airIdHex: res.airIdHex,
      publicHashHex: res.publicHashHex,
      returnDataMagic: res.returnData.magic,
      fundSig: res.signatures.fund ?? null,
      verifySig: res.signatures.verify,
      closeSig: res.signatures.close,
      sweepSig: res.signatures.sweep ?? null,
      computeUnits: res.computeUnits != null ? Number(res.computeUnits) : null,
      rentRefundedLamports: Number(res.rentRefundedLamports),
      sessionSweptLamports: res.sessionSweptLamports != null ? Number(res.sessionSweptLamports) : null,
      timings: res.timings,
      counts: res.counts,
    };
  } catch (err) {
    setProgress(0, 'Failed.');
    showError(err);
    window.__lastVerifyResult = { verified: false, error: String(err) };
  } finally {
    runBtn.disabled = !currentSigner;
    proveOnlyBtn.disabled = false;
  }
}

runBtn.addEventListener('click', () => runFullFlow());

resumeBtn.addEventListener('click', () => {
  try {
    const raw = localStorage.getItem(STORAGE_KEY);
    if (raw) runFullFlow(JSON.parse(raw));
  } catch (err) {
    showError(err);
  }
});

recoverBtn.addEventListener('click', async () => {
  clearError();
  recoverBtn.disabled = true;
  try {
    const client = makeClient();
    const recovered = await client.recoverAllSessions({ signer: currentSigner ?? undefined });
    for (const r of recovered) {
      log(
        `Recovered ${formatSol(r.recoveredLamports)} from session ${r.sessionAddress} (${r.closedAccounts.length} staging account(s) closed, ${r.remainingSessionLamports} lamports left).`,
      );
    }
    if (recovered.length === 0) {
      log('No pending sessions found to recover.');
    }
    localStorage.removeItem(STORAGE_KEY);
    resumeBtn.classList.add('hidden');
    recoverBtn.classList.add('hidden');
  } catch (err) {
    showError(err);
  } finally {
    recoverBtn.disabled = false;
  }
});

// Boot.
coiBadge.textContent = self.crossOriginIsolated ? 'COI: yes (1T default)' : 'single-threaded (no COI needed)';
initWalletStandardDiscovery();
try {
  if (localStorage.getItem(STORAGE_KEY)) resumeBtn.classList.remove('hidden');
} catch {
  // Ignore.
}
makeClient();
try {
  const pending = await currentClient.listPendingSessions();
  if (pending.length > 0) recoverBtn.classList.remove('hidden');
} catch {
  // Ignore.
}
await refreshEstimate();
window.__demoReady = true;
