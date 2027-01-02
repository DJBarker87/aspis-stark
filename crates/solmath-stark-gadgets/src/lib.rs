//! Gadgets for the solmath-stark circuit API.
//!
//! A gadget is a plain function that takes `&mut Circuit`, an instance name
//! and its inputs, allocates namespaced columns, adds named constraints and
//! witness rules, and returns its outputs. Two kinds of value flow between
//! gadgets:
//!
//! * [`Val`]: an expression evaluated row by row, for gadgets that hold on a
//!   set of rows ([`basic`], [`amount`]);
//! * [`Wire`]: one field value at a fixed place (a constant, a trace cell or a
//!   private input), for gadgets built on the shared [`Poseidon2Unit`]
//!   ([`poseidon`], [`merkle`]).
//!
//! The table of gadgets with their columns, degrees and rows is in the
//! crate README.

pub mod amount;
pub mod basic;
pub mod merkle;
pub mod poseidon;
pub mod templates;
pub mod unit;
pub mod val;
pub mod wire;

pub use amount::{add_no_overflow, amount64, amount_rows, conserve, conserve_rows, limbs_of, Amount64, LIMBS, LIMB_BITS};
pub use basic::{boolean, conditional_equal, is_equal, is_zero, less_than, less_than_unchecked, range_check, range_check_with, select, On};
pub use merkle::{merkle_membership, merkle_path, MerkleDomains, MerklePath};
pub use poseidon::{compress, hash, hash_state, poseidon2_permute};
pub use unit::Poseidon2Unit;
pub use val::Val;
pub use wire::{Digest, Wire};
