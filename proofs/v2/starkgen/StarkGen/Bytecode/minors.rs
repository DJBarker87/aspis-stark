// Nonzero coefficients of the two rank minors for identity tau and
// current/successor openings. Build with optimised solmath-fields 0.1.0.
use solmath_fields::quintic::{circle_point_from_param_f, Quintic as F};

fn det(mut a: Vec<Vec<F>>) -> F {
    let mut d = F::ONE;
    for j in 0..a.len() {
        let p = (j..a.len()).find(|&i| a[i][j] != F::ZERO).expect("singular");
        if p != j {
            a.swap(p, j);
            d = F::ZERO.sub(d);
        }
        d = d.mul(a[j][j]);
        let inv = a[j][j].try_inv().unwrap();
        for i in j + 1..a.len() {
            let s = a[i][j].mul(inv);
            for k in j..a.len() {
                a[i][k] = a[i][k].sub(s.mul(a[j][k]));
            }
        }
    }
    assert_ne!(d, F::ZERO);
    d
}

fn eq(x: &[F; 10], j: usize) -> F {
    x.iter().enumerate().fold(F::ONE, |v, (i, &x)| {
        v.mul(if j >> (9 - i) & 1 == 1 { x } else { F::ONE.sub(x) })
    })
}

fn ood(t: F, j: usize) -> F {
    let z = circle_point_from_param_f(t).unwrap();
    let mut a = z.x;
    let mut v = if j & 1 == 1 { z.y } else { F::ONE };
    for i in 1..10 {
        if j >> i & 1 == 1 {
            v = v.mul(a);
        }
        a = a.square().double().sub(F::ONE);
    }
    v
}

fn components(x: F) -> [F; 5] {
    x.0.map(|v| F([v, 0, 0, 0, 0]))
}

fn main() {
    let alpha = core::array::from_fn(|j| F([2 + j as u32, 1, 0, 0, 0]));
    let mut next = alpha;
    let mut carry = F::ONE;
    for v in next.iter_mut().rev() {
        let bc = v.mul(carry);
        *v = v.add(carry).sub(bc.double());
        carry = bc;
    }
    let dense = |j| [eq(&alpha, j), eq(&next, j), ood(F([0, 1, 0, 0, 0]), j),
                     ood(F([1, 1, 0, 0, 0]), j)];
    // Transpose the selected columns. The spare entries lie in F.
    let spare = det((0..4).map(|j| dense(j).to_vec()).collect());
    let base = det((513..533).map(|j| dense(j).into_iter().flat_map(components).collect()).collect());
    let mut p = F::ONE;
    let mask = det((0..5).map(|_| {
        let v = components(p).to_vec();
        p = p.mul(alpha[0]);
        v
    }).collect());
    println!("base {:?}\nmask {:?}\nspare {:?}", base.0, mask.0, spare.0);
}
