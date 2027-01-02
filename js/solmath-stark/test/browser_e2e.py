#!/usr/bin/env python3
"""Playwright browser end-to-end test for js/solmath-stark/demo.

Serves js/solmath-stark/ from a plain static HTTP server (NO COOP/COEP headers),
opens /demo/index.html in headless Chromium, generates an ephemeral keypair,
clicks "Prove & Verify on Solana" once, and asserts on-chain verification,
ASTKRES1 return data, 1 wallet prompt, and rent refund.

Usage:
  TEST_RPC_URL=http://127.0.0.1:18999 python3 test/browser_e2e.py
"""
import functools
import http.server
import json
import os
import pathlib
import socketserver
import sys
import threading
import urllib.parse

from playwright.sync_api import sync_playwright

HERE = pathlib.Path(__file__).resolve().parent
PKG_ROOT = HERE.parent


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


class QuietStaticHandler(http.server.SimpleHTTPRequestHandler):
    extensions_map = {
        **http.server.SimpleHTTPRequestHandler.extensions_map,
        ".js": "application/javascript; charset=utf-8",
        ".mjs": "application/javascript; charset=utf-8",
        ".wasm": "application/wasm",
        ".css": "text/css; charset=utf-8",
    }

    def log_message(self, format, *args):
        pass


def main():
    rpc_url = os.environ.get("TEST_RPC_URL", "http://127.0.0.1:18999")
    cluster = os.environ.get("TEST_CLUSTER", "localnet")
    mode = os.environ.get("TEST_MODE", "full")  # "full" or "local-only"

    handler = functools.partial(QuietStaticHandler, directory=str(PKG_ROOT))
    httpd = socketserver.TCPServer(("127.0.0.1", 0), handler)
    port = httpd.server_address[1]
    t = threading.Thread(target=httpd.serve_forever, daemon=True)
    t.start()

    try:
        qs = urllib.parse.urlencode({"cluster": cluster, "rpc": rpc_url})
        url = f"http://127.0.0.1:{port}/demo/index.html?{qs}"

        with sync_playwright() as p:
            exe = find_chromium_executable()
            launch_kwargs = {"headless": True}
            if exe:
                launch_kwargs["executable_path"] = exe
            browser = p.chromium.launch(**launch_kwargs)
            page = browser.new_page()

            page_errors = []
            page.on("pageerror", lambda e: page_errors.append(str(e)))
            page.on("console", lambda m: page_errors.append(m.text) if m.type == "error" else None)

            page.goto(url, wait_until="networkidle")
            page.wait_for_function("window.__demoReady === true", timeout=30_000)

            coi = page.evaluate("() => self.crossOriginIsolated")
            assert coi is False, f"expected plain static host without COI, got {coi}"

            est_proof = page.locator("#est-proof").inner_text()
            assert "58,796" in est_proof, f"unexpected proof estimate: {est_proof}"

            if mode == "local-only":
                page.click("#prove-only-btn")
                page.wait_for_function("window.__lastLocalProof !== undefined", timeout=60_000)
                res = page.evaluate("() => window.__lastLocalProof")
                assert res.get("ok") is True, f"local browser proof failed: {res}"
                print("BROWSER_LOCAL_PROOF", json.dumps(res), flush=True)
            else:
                page.click("#ephemeral-wallet-btn")
                page.wait_for_function(
                    "() => !document.getElementById('run-btn').disabled",
                    timeout=30_000,
                )
                page.click("#run-btn")
                page.wait_for_function("window.__lastVerifyResult !== undefined", timeout=120_000)
                res = page.evaluate("() => window.__lastVerifyResult")
                assert res.get("verified") is True, f"browser E2E verify failed: {res} (errors={page_errors})"
                assert res.get("signingMode") == "session", f"expected default session mode: {res}"
                assert res.get("returnDataMagic") == "ASTKRES1", f"unexpected returnDataMagic: {res}"
                assert res["counts"]["walletPrompts"] == 1, f"expected 1 wallet prompt: {res}"
                assert res["rentRefundedLamports"] > 400_000_000, f"expected rent refund: {res}"
                assert (res.get("sessionSweptLamports") or 0) > 400_000_000, f"expected session sweep: {res}"
                assert not page.locator("#result-section").evaluate("el => el.classList.contains('hidden')")
                print("BROWSER_E2E_RESULT", json.dumps(res), flush=True)

            browser.close()
    finally:
        httpd.shutdown()


if __name__ == "__main__":
    main()
