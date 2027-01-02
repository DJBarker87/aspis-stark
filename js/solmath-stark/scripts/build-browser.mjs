#!/usr/bin/env node
// Produces a self-contained browser ESM bundle (dist/browser.js) for plain static
// hosts with no bundler or CDN dependencies. The Web Worker (dist/worker.js) and
// wasm-bindgen files (wasm/web/*) remain separate static files loaded relative to
// import.meta.url.
import { build } from 'esbuild';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const pkgRoot = path.resolve(__dirname, '..');

await build({
  entryPoints: [path.join(pkgRoot, 'dist/index.js')],
  outfile: path.join(pkgRoot, 'dist/browser.js'),
  bundle: true,
  format: 'esm',
  platform: 'browser',
  target: ['es2022'],
  sourcemap: false,
  minify: false,
  external: ['node:module'],
});

console.log('Built dist/browser.js');
