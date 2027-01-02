#!/usr/bin/env python3
"""Benchmarks the wasm32 prover in headless Chromium via Playwright.

Serves crates/solmath-stark-wasm/pkg over a local HTTP server (plain static host
without COOP/COEP for single-threaded mode; with COOP/COEP when --threads is
passed), runs proving inside a Web Worker, and prints JSON lines with proveMs,
verifyMs, memoryBytes, proofBytes, and sha256.
"""
import argparse
import functools
import http.server
import json
import os
import pathlib
import socketserver
import sys
import threading

from playwright.sync_api import sync_playwright

HERE = pathlib.Path(__file__).resolve().parent
PKG_DIR = HERE.parent / "pkg"

HTML_SINGLE = """<!doctype html>
<html><body><script type="module">
window.__runCase = (caseName) => new Promise((resolve, reject) => {
  const worker = new Worker('/worker.mjs', { type: 'module' });
  worker.onmessage = (e) => {
    worker.terminate();
    if (e.data.error) reject(new Error(e.data.error));
    else resolve(e.data);
  };
  worker.onerror = (err) => {
    worker.terminate();
    reject(new Error(err.message || 'worker error'));
  };
  worker.postMessage({ caseName, threads: false });
});
window.__ready = true;
</script></body></html>
"""

HTML_THREADS = """<!doctype html>
<html><body><script type="module">
window.__runCase = (caseName, numThreads) => new Promise((resolve, reject) => {
  const worker = new Worker('/worker.mjs', { type: 'module' });
  worker.onmessage = (e) => {
    worker.terminate();
    if (e.data.error) reject(new Error(e.data.error));
    else resolve(e.data);
  };
  worker.onerror = (err) => {
    worker.terminate();
    reject(new Error(err.message || 'worker error'));
  };
  worker.postMessage({ caseName, threads: true, numThreads });
});
window.__ready = true;
</script></body></html>
"""

WORKER_JS = """
async function sha256Hex(bytes) {
  const buf = await crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(buf)).map(b => b.toString(16).padStart(2, '0')).join('');
}

self.onmessage = async (e) => {
  try {
    const { caseName, threads, numThreads } = e.data;
    const modPath = threads ? '/web-threads/solmath_stark_wasm.js' : '/web/solmath_stark_wasm.js';
    const wasm = await import(modPath);
    await wasm.default();
    if (threads) {
      await wasm.initThreadPool(numThreads || Math.min(navigator.hardwareConcurrency || 4, 8));
    }
    const seed = new Uint8Array(32).fill(7);
    let desc, witness;
    if (caseName === 'fib-n10') {
      desc = wasm.demoCircuit('fib', 10, 13, 21);
      witness = wasm.demoFibWitness(10, 2, 3);
    } else if (caseName === 'fib-n12') {
      desc = wasm.demoCircuit('fib', 12, 13, 21);
      witness = wasm.demoFibWitness(12, 2, 3);
    } else if (caseName === 'chain-n10') {
      desc = wasm.demoCircuit('chain', 10, 13, 21);
      const init = Uint32Array.from({ length: 24 }, (_, i) => 1000 + 17 * i);
      witness = wasm.demoChainWitness(10, init);
    } else {
      throw new Error('unknown case: ' + caseName);
    }
    const checkRes = JSON.parse(wasm.check(desc, witness.trace, witness.publicInputs));
    if (!checkRes.ok) throw new Error('check failed: ' + JSON.stringify(checkRes));

    const t0 = performance.now();
    const proof = wasm.prove(desc, witness.trace, witness.publicInputs, seed);
    const proveMs = performance.now() - t0;

    const tv0 = performance.now();
    const ok = wasm.verify(desc, witness.publicInputs, proof);
    const verifyMs = performance.now() - tv0;
    if (!ok) throw new Error('verify returned false');

    self.postMessage({
      case: caseName,
      version: wasm.version(),
      crossOriginIsolated: self.crossOriginIsolated,
      proofBytes: proof.length,
      proveMs: Number(proveMs.toFixed(1)),
      verifyMs: Number(verifyMs.toFixed(2)),
      memoryBytes: wasm.memoryBytes(),
      sha256: await sha256Hex(proof),
    });
  } catch (err) {
    self.postMessage({ error: String(err && err.stack ? err.stack : err) });
  }
};
"""


class BenchHandler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args, coi=False, **kwargs):
        self._coi = coi
        super().__init__(*args, directory=str(PKG_DIR), **kwargs)

    def end_headers(self):
        if self._coi:
            self.send_header("Cross-Origin-Opener-Policy", "same-origin")
            self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
        super().end_headers()

    def do_GET(self):
        if self.path == "/index.html" or self.path == "/":
            body = (HTML_THREADS if self._coi else HTML_SINGLE).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if self.path == "/worker.mjs":
            body = WORKER_JS.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/javascript; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if self.path == "/web-threads/" or self.path == "/web-threads":
            js_file = PKG_DIR / "web-threads" / "solmath_stark_wasm.js"
            body = js_file.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "application/javascript; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        super().do_GET()

    def log_message(self, format, *args):
        pass


def find_chromium_executable():
    env_path = os.environ.get("CHROMIUM_PATH")
    if env_path and os.path.exists(env_path):
        return env_path
    cache_roots = [
        pathlib.Path.home() / "Library" / "Caches" / "ms-playwright",
        pathlib.Path.home() / ".cache" / "ms-playwright",
    ]
    for root in cache_roots:
        if not root.exists():
            continue
        for pat in [
            "chromium_headless_shell-*/chrome-headless-shell-*/chrome-headless-shell",
            "chromium-*/chrome-mac*/Google Chrome for Testing.app/Contents/MacOS/Google Chrome for Testing",
            "chromium-*/chrome-linux/chrome",
        ]:
            matches = sorted(root.glob(pat), reverse=True)
            if matches:
                return str(matches[0])
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", action="store_true")
    ap.add_argument("--num-threads", type=int, default=4)
    ap.add_argument("cases", nargs="*", default=["fib-n10", "fib-n12", "chain-n10"])
    args = ap.parse_args()

    handler = functools.partial(BenchHandler, coi=args.threads)
    httpd = socketserver.TCPServer(("127.0.0.1", 0), handler)
    port = httpd.server_address[1]
    t = threading.Thread(target=httpd.serve_forever, daemon=True)
    t.start()

    try:
        with sync_playwright() as p:
            exe = find_chromium_executable()
            launch_kwargs = {"headless": True}
            if exe:
                launch_kwargs["executable_path"] = exe
            browser = p.chromium.launch(**launch_kwargs)
            page = browser.new_page()
            page.goto(f"http://127.0.0.1:{port}/index.html")
            page.wait_for_function("window.__ready === true")
            for c in args.cases:
                if args.threads:
                    res = page.evaluate("([c, n]) => window.__runCase(c, n)", [c, args.num_threads])
                else:
                    res = page.evaluate("(c) => window.__runCase(c)", c)
                print(json.dumps(res), flush=True)
            browser.close()
    finally:
        httpd.shutdown()


if __name__ == "__main__":
    main()
