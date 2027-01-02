//! Field types of the verifier, from solmath-fields.

pub use solmath_fields::decic::{gamma_sample_g, ordinary_sample_g, DenseDotGF};
pub use solmath_fields::quintic::{
    circle_point_from_param_f, double_x_f, fold_m31, gamma_sample_f, ordinary_sample_f, red1, red_u64,
    DenseDot, Prepared, QuinticCirclePoint, P_U32, P_U64,
};
pub use solmath_fields::{Decic as G, Quintic as F, M31, P};
