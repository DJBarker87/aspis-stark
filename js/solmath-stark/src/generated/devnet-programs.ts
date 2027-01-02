// Generated from crates/aspis-stark-program/DEVNET.md by scripts/sync-devnet.mjs.
// Do not edit by hand; run `npm run sync-devnet` to regenerate.
import type { Address } from '@solana/kit';

export interface ProgramIds {
  verifier: Address;
  caller: Address;
  upload: Address;
}

/**
 * Program IDs for the Solana devnet deployment.
 * Single source of truth: `crates/aspis-stark-program/DEVNET.md` (cross-checked against `solmath_stark_cpi::devnet`).
 */
export const DEVNET_PROGRAMS: Readonly<ProgramIds> = Object.freeze({
  verifier: 'JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x' as Address,
  caller: '5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK' as Address,
  upload: '6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk' as Address,
});
