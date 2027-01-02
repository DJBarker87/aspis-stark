#!/usr/bin/env node
// Copies the built wasm-bindgen packages from crates/solmath-stark-wasm/pkg into
// js/solmath-stark/wasm so the package is self-contained for browser, Node, and npm pack.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const pkgRoot = path.resolve(__dirname, '..');
const srcPkg = path.resolve(pkgRoot, '../../crates/solmath-stark-wasm/pkg');
const dstRoot = path.join(pkgRoot, 'wasm');

for (const target of ['web', 'node']) {
  const src = path.join(srcPkg, target);
  if (!fs.existsSync(src)) {
    throw new Error(`Missing wasm build at ${src}. Run crates/solmath-stark-wasm/build.sh first.`);
  }
  const dst = path.join(dstRoot, target);
  fs.rmSync(dst, { recursive: true, force: true });
  fs.mkdirSync(dst, { recursive: true });
  for (const name of fs.readdirSync(src)) {
    if (name === '.gitignore' || name === 'package.json') continue;
    fs.copyFileSync(path.join(src, name), path.join(dst, name));
  }
  // wasm-bindgen --target nodejs emits CommonJS (.js); mark wasm/node as commonjs
  // so it loads cleanly inside our "type": "module" package.
  if (target === 'node') {
    fs.writeFileSync(path.join(dst, 'package.json'), '{"type":"commonjs"}\n');
  }
}

console.log('Synced wasm/web and wasm/node into js/solmath-stark/wasm');
