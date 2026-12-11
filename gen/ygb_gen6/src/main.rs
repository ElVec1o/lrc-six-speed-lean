// ygb_tree: independent reimplementation (from the text of Yi-Gill-Kim-Bu, arXiv 2610.40694 v3, Section 14 and 22)
// of the reduced-basis flag tree with the sharper pruning test, n = 4, 5, 6.
// All decisions on (R), (S), ball radii, enumeration bounds are in exact integer arithmetic (i128, overflow-checked).
// Floating point only proposes ball centres and loop bounds.
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const MX: usize = 6;
thread_local! { static LASTPP: std::cell::RefCell<(usize, usize, usize, usize)> = std::cell::RefCell::new((0, 0, 0, 0)); }
type V = [i64; MX];
const P40: i128 = 1i128 << 40;

#[derive(Clone)]
struct Ball {
    t: [i64; MX], // centre in basis coordinates, units 2^-40, in [0,2^40)
    r: i128,      // radius = r * 2^-30 (dyadic balls); root ball: exact (n-2)/(2n)
    root: bool,
}

#[derive(Clone)]
struct Node {
    n: usize,
    m: usize, // rank of Lambda = n-k
    k: usize, // depth
    b: [V; MX],
    d: [V; MX],
    det: i128,
    adj: [[i128; MX]; MX],
    wn: [i128; MX], // w_j^2 = wn[j]/det
    chol: [[f64; MX]; MX],
    dpar: i128,
    balls: Vec<Ball>,
    hp: [V; MX],
    e: V,            // e in Lambda^- (parent lattice) with h_k . e = 1 (R+ data); zero at the root
    ab: [i128; MX],  // adj(Gamma) beta, beta_i = <b_i, e>
}

#[derive(Clone, Copy)]
struct Cfg {
    n: usize,
    starts: usize,
    maxballs: usize,
    leafsamp: usize,
    leafbb: bool,
    leaflp: usize,
    ball_mode: usize, // 0 = proposals as described, 1 = single best ball only
}

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn isqrt(x: i128) -> i128 {
    if x <= 0 {
        return 0;
    }
    let mut r = (x as f64).sqrt() as i128;
    while r * r > x {
        r -= 1;
    }
    while (r + 1) * (r + 1) <= x {
        r += 1;
    }
    r
}

// ---------- small exact linear algebra ----------
fn det_generic(a: &Vec<Vec<i128>>) -> i128 {
    // Bareiss
    let m = a.len();
    if m == 0 {
        return 1;
    }
    let mut a = a.clone();
    let mut sign = 1i128;
    let mut prev = 1i128;
    for k in 0..m - 1 {
        if a[k][k] == 0 {
            let mut sw = None;
            for i in k + 1..m {
                if a[i][k] != 0 {
                    sw = Some(i);
                    break;
                }
            }
            match sw {
                None => return 0,
                Some(i) => {
                    a.swap(k, i);
                    sign = -sign;
                }
            }
        }
        for i in k + 1..m {
            for j in k + 1..m {
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) / prev;
            }
        }
        prev = a[k][k];
    }
    sign * a[m - 1][m - 1]
}

fn adj_det(g: &[[i128; MX]; MX], m: usize) -> (i128, [[i128; MX]; MX]) {
    let mut adj = [[0i128; MX]; MX];
    match m {
        1 => {
            adj[0][0] = 1;
            (g[0][0], adj)
        }
        2 => {
            adj[0][0] = g[1][1];
            adj[1][1] = g[0][0];
            adj[0][1] = -g[0][1];
            adj[1][0] = -g[1][0];
            (g[0][0] * g[1][1] - g[0][1] * g[1][0], adj)
        }
        3 => {
            let c = |i: usize, j: usize| g[i][j];
            adj[0][0] = c(1, 1) * c(2, 2) - c(1, 2) * c(2, 1);
            adj[0][1] = -(c(0, 1) * c(2, 2) - c(0, 2) * c(2, 1));
            adj[0][2] = c(0, 1) * c(1, 2) - c(0, 2) * c(1, 1);
            adj[1][0] = -(c(1, 0) * c(2, 2) - c(1, 2) * c(2, 0));
            adj[1][1] = c(0, 0) * c(2, 2) - c(0, 2) * c(2, 0);
            adj[1][2] = -(c(0, 0) * c(1, 2) - c(0, 2) * c(1, 0));
            adj[2][0] = c(1, 0) * c(2, 1) - c(1, 1) * c(2, 0);
            adj[2][1] = -(c(0, 0) * c(2, 1) - c(0, 1) * c(2, 0));
            adj[2][2] = c(0, 0) * c(1, 1) - c(0, 1) * c(1, 0);
            let det = c(0, 0) * adj[0][0] + c(0, 1) * adj[1][0] + c(0, 2) * adj[2][0];
            (det, adj)
        }
        _ => {
            let mut full = vec![vec![0i128; m]; m];
            for i in 0..m {
                for j in 0..m {
                    full[i][j] = g[i][j];
                }
            }
            let det = det_generic(&full);
            for i in 0..m {
                for j in 0..m {
                    // adj[j][i] = (-1)^(i+j) minor(i,j)
                    let mut mm = Vec::new();
                    for a in 0..m {
                        if a == i {
                            continue;
                        }
                        let mut row = Vec::new();
                        for b in 0..m {
                            if b == j {
                                continue;
                            }
                            row.push(full[a][b]);
                        }
                        mm.push(row);
                    }
                    let mn = det_generic(&mm);
                    adj[j][i] = if (i + j) % 2 == 0 { mn } else { -mn };
                }
            }
            (det, adj)
        }
    }
}

fn cholesky(g: &[[i128; MX]; MX], m: usize) -> [[f64; MX]; MX] {
    let mut l = [[0f64; MX]; MX];
    for i in 0..m {
        for j in 0..=i {
            let mut s = g[i][j] as f64;
            for k in 0..j {
                s -= l[i][k] * l[j][k];
            }
            if i == j {
                l[i][i] = s.max(1e-300).sqrt();
            } else {
                l[i][j] = s / l[j][j];
            }
        }
    }
    l
}

fn finish_node(n: usize, k: usize, b: [V; MX], d: [V; MX], m: usize, dpar: i128) -> Node {
    let mut g = [[0i128; MX]; MX];
    for i in 0..m {
        for j in 0..m {
            let mut s = 0i128;
            for x in 0..n {
                s += b[i][x] as i128 * b[j][x] as i128;
            }
            g[i][j] = s;
        }
    }
    let (det, adj) = adj_det(&g, m);
    assert!(det > 0, "non-positive Gram determinant");
    let mut wn = [0i128; MX];
    for j in 0..n {
        let mut s = 0i128;
        for a in 0..m {
            for c in 0..m {
                s += b[a][j] as i128 * adj[a][c] * b[c][j] as i128;
            }
        }
        wn[j] = s;
    }
    let chol = cholesky(&g, m);
    Node { n, m, k, b, d, det, adj, wn, chol, dpar, balls: Vec::new(), hp: [[0i64; MX]; MX], e: [0i64; MX], ab: [0i128; MX] }
}

fn gs_mu(b: &[V; MX], m: usize, n: usize) -> ([[f64; MX]; MX], [f64; MX]) {
    let mut mu = [[0f64; MX]; MX];
    let mut bs = [0f64; MX];
    let mut ortho = [[0f64; MX]; MX];
    for i in 0..m {
        for x in 0..n {
            ortho[i][x] = b[i][x] as f64;
        }
        for j in 0..i {
            let mut dot = 0f64;
            for x in 0..n {
                dot += b[i][x] as f64 * ortho[j][x];
            }
            mu[i][j] = dot / bs[j];
            for x in 0..n {
                ortho[i][x] -= mu[i][j] * ortho[j][x];
            }
        }
        let mut s = 0f64;
        for x in 0..n {
            s += ortho[i][x] * ortho[i][x];
        }
        bs[i] = s;
    }
    (mu, bs)
}

fn lll(b: &mut [V; MX], d: &mut [V; MX], m: usize, n: usize) {
    let mut k = 1;
    let mut guard = 0;
    while k < m {
        guard += 1;
        assert!(guard < 100000, "LLL runaway");
        let (mu, bs) = gs_mu(b, m, n);
        let mut did = false;
        for j in (0..k).rev() {
            if mu[k][j].abs() > 0.5 + 1e-9 {
                let q = mu[k][j].round() as i64;
                if q != 0 {
                    for x in 0..n {
                        b[k][x] -= q * b[j][x];
                        d[j][x] += q * d[k][x];
                    }
                    did = true;
                    break;
                }
            }
        }
        if did {
            continue;
        }
        if bs[k] >= (0.75 - mu[k][k - 1] * mu[k][k - 1]) * bs[k - 1] {
            k += 1;
        } else {
            b.swap(k, k - 1);
            d.swap(k, k - 1);
            if k > 1 {
                k -= 1;
            }
        }
    }
}

// child of node p with coefficient vector c (primitive in Z^m): returns (child, h) where h = sum c_i d_i
fn make_child(p: &Node, c: &[i64; MX]) -> (Node, V) {
    let m = p.m;
    let n = p.n;
    let mut mm = [[0i64; MX]; MX];
    let mut mi = [[0i64; MX]; MX];
    for i in 0..m {
        mm[i][i] = 1;
        mi[i][i] = 1;
    }
    let mut v = *c;
    loop {
        let mut piv = usize::MAX;
        let mut cnt = 0;
        for i in 0..m {
            if v[i] != 0 {
                cnt += 1;
                if piv == usize::MAX || v[i].abs() < v[piv].abs() {
                    piv = i;
                }
            }
        }
        assert!(piv != usize::MAX);
        if cnt == 1 {
            break;
        }
        for q in 0..m {
            if q != piv && v[q] != 0 {
                let f = v[q] / v[piv];
                if f != 0 {
                    v[q] -= f * v[piv];
                    for r in 0..m {
                        mm[r][q] -= f * mm[r][piv];
                    }
                    for x in 0..m {
                        mi[piv][x] += f * mi[q][x];
                    }
                }
            }
        }
    }
    let mut piv = 0;
    for i in 0..m {
        if v[i] != 0 {
            piv = i;
        }
    }
    assert!(v[piv].abs() == 1, "c not primitive");
    if v[piv] < 0 {
        for r in 0..m {
            mm[r][piv] = -mm[r][piv];
        }
        for x in 0..m {
            mi[piv][x] = -mi[piv][x];
        }
    }
    if piv != 0 {
        for r in 0..m {
            let t = mm[r][0];
            mm[r][0] = mm[r][piv];
            mm[r][piv] = t;
        }
        mi.swap(0, piv);
    }
    // new basis from columns 1..m of mm; duals from rows 1..m of mi
    let mut nb = [[0i64; MX]; MX];
    let mut nd = [[0i64; MX]; MX];
    for z in 1..m {
        for i in 0..m {
            for x in 0..n {
                nb[z - 1][x] += mm[i][z] * p.b[i][x];
                nd[z - 1][x] += mi[z][i] * p.d[i][x];
            }
        }
    }
    let mut h = [0i64; MX];
    for i in 0..m {
        for x in 0..n {
            h[x] += c[i] * p.d[i][x];
        }
    }
    let m2 = m - 1;
    lll(&mut nb, &mut nd, m2, n);
    if cfg!(debug_assertions) || std::env::var("YGB_CHECK").is_ok() {
        for i in 0..m2 {
            for j in 0..m2 {
                let mut s = 0i64;
                for x in 0..n {
                    s += nd[i][x] * nb[j][x];
                }
                assert!(s == if i == j { 1 } else { 0 }, "dual check failed");
            }
        }
        for j in 0..m2 {
            // h . b'_j = 0
            let mut s = 0i64;
            for x in 0..n {
                s += h[x] * nb[j][x];
            }
            assert!(s == 0, "h not orthogonal");
        }
    }
    let mut node = finish_node(n, p.k + 1, nb, nd, m2, p.det);
    node.hp = p.hp;
    node.hp[p.k] = h;
    let y = bezout_vec(c, m);
    let mut e = [0i64; MX];
    for i in 0..m {
        for x in 0..n {
            e[x] += y[i] * p.b[i][x];
        }
    }
    node.e = e;
    set_ab(&mut node);
    (node, h)
}

// alive cell (convex polygon, basis coordinates) of a leaf containing the point t (f64), by half-plane clipping
fn alive_cell(nd: &Node, t: [f64; 2]) -> Vec<[f64; 2]> {
    let n = nd.n;
    let lam = 1.0 / n as f64;
    let mut poly: Vec<[f64; 2]> = vec![[t[0] - 3.0, t[1] - 3.0], [t[0] + 3.0, t[1] - 3.0], [t[0] + 3.0, t[1] + 3.0], [t[0] - 3.0, t[1] + 3.0]];
    for j in 0..n {
        let a = [nd.b[0][j] as f64, nd.b[1][j] as f64];
        let x = a[0] * t[0] + a[1] * t[1];
        let kap = (x - lam).floor();
        // kap + lam <= a.s <= kap + 1 - lam
        for (sgn, rhs) in [(1.0f64, kap + lam), (-1.0f64, -(kap + 1.0 - lam))] {
            // keep sgn*a.s >= rhs
            let mut np: Vec<[f64; 2]> = Vec::new();
            let m = poly.len();
            for i in 0..m {
                let p = poly[i];
                let q = poly[(i + 1) % m];
                let fp = sgn * (a[0] * p[0] + a[1] * p[1]) - rhs;
                let fq = sgn * (a[0] * q[0] + a[1] * q[1]) - rhs;
                if fp >= 0.0 {
                    np.push(p);
                }
                if (fp > 0.0 && fq < 0.0) || (fp < 0.0 && fq > 0.0) {
                    let u = fp / (fp - fq);
                    np.push([p[0] + u * (q[0] - p[0]), p[1] + u * (q[1] - p[1])]);
                }
            }
            poly = np;
            if poly.is_empty() {
                return poly;
            }
        }
    }
    poly
}

fn envu(name: &str) -> usize {
    std::env::var(name).ok().map(|x| x.parse().unwrap()).unwrap_or(0)
}

// lift h = sum c_i d_i of the child class c
fn lift_h(p: &Node, c: &[i64; MX]) -> V {
    let mut h = [0i64; MX];
    for i in 0..p.m {
        if c[i] != 0 {
            for x in 0..p.n {
                h[x] += c[i] * p.d[i][x];
            }
        }
    }
    h
}

// KZ-prefix test for the chain hp[0..k] + h. Returns 0: no violation found; 1: violation at level k (R+);
// 2: violation only at a deeper level (Babai witness). f64 with a strict relative margin (measurement only).
fn kz_level(p: &Node, c: &[i64; MX]) -> u8 {
    let k = p.k;
    let n = p.n;
    if k == 0 {
        return 0;
    }
    let mut g = [[0f64; MX]; MX];
    let mut ms = [0f64; MX];
    for i in 0..k {
        for x in 0..n {
            g[i][x] = p.hp[i][x] as f64;
        }
        for j in 0..i {
            let mut dot = 0f64;
            for x in 0..n {
                dot += p.hp[i][x] as f64 * g[j][x];
            }
            let mu = dot / ms[j];
            for x in 0..n {
                g[i][x] -= mu * g[j][x];
            }
        }
        ms[i] = (0..n).map(|x| g[i][x] * g[i][x]).sum();
    }
    let h = lift_h(p, c);
    let mut w = [0f64; MX];
    for x in 0..n {
        w[x] = h[x] as f64;
    }
    let mut res = 0u8;
    for i in (0..k).rev() {
        let dot: f64 = (0..n).map(|x| w[x] * g[i][x]).sum();
        let q = (dot / ms[i]).round();
        if q != 0.0 {
            for x in 0..n {
                w[x] -= q * p.hp[i][x] as f64;
            }
        }
        let mut pr: f64 = (0..n).map(|x| w[x] * w[x]).sum();
        for j in 0..i {
            let dj: f64 = (0..n).map(|x| w[x] * g[j][x]).sum();
            pr -= dj * dj / ms[j];
        }
        if pr < ms[i] * (1.0 - 1e-9) {
            if i == k - 1 {
                return 1;
            }
            res = 2;
            break;
        }
    }
    res
}

// free-coordinate normal form (Lemma U): J = coordinates j with e_j in Lambda(p). keep the class +-c iff
// (h_j)_{j in J} is, up to one global sign, nonnegative and nonincreasing.
fn u_keep(p: &Node, c: &[i64; MX], jset: &[usize]) -> bool {
    if jset.is_empty() {
        return true;
    }
    let h = lift_h(p, c);
    // canonical global sign from the part of the class living on Lambda' = Lambda cap {x_J = 0}
    let mut sg = 0i64;
    for i in 0..p.m {
        let mut dot = 0i64;
        for x in 0..p.n {
            if !jset.contains(&x) {
                dot += h[x] * p.b[i][x];
            }
        }
        // h . (b_i with J-coordinates zeroed)
        if dot != 0 {
            sg = dot.signum();
            break;
        }
    }
    let vals: Vec<i64> = jset.iter().map(|&j| h[j]).collect();
    if sg != 0 {
        if !vals.iter().all(|&x| sg * x >= 0) {
            return false;
        }
    } else {
        let pos = vals.iter().all(|&x| x >= 0);
        let neg = vals.iter().all(|&x| x <= 0);
        if !pos && !neg {
            return false;
        }
    }
    for i in 1..vals.len() {
        if vals[i].abs() > vals[i - 1].abs() {
            return false;
        }
    }
    true
}

fn free_coords(nd: &Node) -> Vec<usize> {
    let n = nd.n;
    let mut out = Vec::new();
    for j in 0..n {
        let mut ok = true;
        for x in 0..n {
            let mut s = 0i64;
            for i in 0..nd.m {
                s += nd.d[i][j] * nd.b[i][x];
            }
            if s != (if x == j { 1 } else { 0 }) {
                ok = false;
                break;
            }
        }
        if ok {
            out.push(j);
        }
    }
    out
}

fn admissible(nd: &Node) -> bool {
    let n = nd.n;
    let m = nd.m;
    for j in 0..n {
        let mut allz = true;
        for i in 0..m {
            if nd.b[i][j] != 0 {
                allz = false;
            }
        }
        if allz {
            return false;
        }
    }
    for j in 0..n {
        for l in j + 1..n {
            let mut eq = true;
            let mut neg = true;
            for i in 0..m {
                if nd.b[i][j] != nd.b[i][l] {
                    eq = false;
                }
                if nd.b[i][j] != -nd.b[i][l] {
                    neg = false;
                }
            }
            if eq || neg {
                return false;
            }
        }
    }
    true
}

// ---------- balls ----------
fn dist40(x: i128) -> i128 {
    let f = x.rem_euclid(P40);
    f.min(P40 - f)
}

fn wk_param() -> u32 {
    use std::sync::OnceLock;
    static WK: OnceLock<u32> = OnceLock::new();
    *WK.get_or_init(|| std::env::var("YGB_WK").ok().map(|x| x.parse().unwrap()).unwrap_or(0))
}

fn radius_exact(nd: &Node, t: &[i64; MX]) -> i128 {
    let n = nd.n as i128;
    let mut best: i128 = i128::MAX;
    for j in 0..nd.n {
        let mut s = 0i128;
        for i in 0..nd.m {
            s += t[i] as i128 * nd.b[i][j] as i128;
        }
        let xj = dist40(s);
        let a = n * xj - P40;
        if a <= 0 {
            return 0;
        }
        assert!(nd.wn[j] > 0);
        let r;
        let wk = wk_param();
        if wk > 0 {
            // weights rounded up to multiples of 2^-wk: W = ceil(w_j 2^wk), smallest integer with W^2 det >= wn 4^wk
            let target = nd.wn[j].checked_mul(1i128 << (2 * wk)).expect("wk overflow");
            let mut w = isqrt(target / nd.det);
            while w * w * nd.det < target {
                w += 1;
            }
            // r <= a * 2^(wk-10) / (n W)
            r = (a << (wk - 10)) / (n * w);
        } else {
            // r^2 <= a^2 * det / (n^2 * 2^20 * wn_j)
            let num = a.checked_mul(a).unwrap().checked_mul(nd.det).expect("radius overflow");
            let den = n * n * (1i128 << 20) * nd.wn[j];
            let q = num / den;
            r = isqrt(q);
        }
        if r < best {
            best = r;
        }
    }
    best
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn unif(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
}

fn fobj(nd: &Node, wf: &[f64; MX], t: &[f64; MX]) -> f64 {
    let inv_n = 1.0 / nd.n as f64;
    let mut best = f64::INFINITY;
    for j in 0..nd.n {
        let mut s = 0f64;
        for i in 0..nd.m {
            s += t[i] * nd.b[i][j] as f64;
        }
        s -= s.round();
        let v = (s.abs() - inv_n) / wf[j];
        if v < best {
            best = v;
        }
    }
    best
}


// exact-ish LP for a leaf (m == 2): maximise rho over the polytope of cell k (vector of floor(a_j . t))
fn lp_cell(nd: &Node, wf: &[f64; MX], kk: &[i64; MX]) -> Option<([f64; 2], f64)> {
    let n = nd.n;
    let inv_n = 1.0 / n as f64;
    // constraints c.(t1,t2,rho) >= b
    let mut cs = [[0f64; 3]; 2 * MX];
    let mut bs = [0f64; 2 * MX];
    for j in 0..n {
        let a1 = nd.b[0][j] as f64;
        let a2 = nd.b[1][j] as f64;
        cs[2 * j] = [a1, a2, -wf[j]];
        bs[2 * j] = kk[j] as f64 + inv_n;
        cs[2 * j + 1] = [-a1, -a2, -wf[j]];
        bs[2 * j + 1] = -(kk[j] as f64 + 1.0) + inv_n;
    }
    let nc = 2 * n;
    let mut best: Option<([f64; 2], f64)> = None;
    let mut bz = f64::NEG_INFINITY;
    for i in 0..nc {
        for j in i + 1..nc {
            let (c1, b1) = (&cs[i], bs[i]);
            let (c2, b2) = (&cs[j], bs[j]);
            for l in j + 1..nc {
                let (c3, b3) = (&cs[l], bs[l]);
                let m23 = c2[1] * c3[2] - c2[2] * c3[1];
                let m13 = c2[0] * c3[2] - c2[2] * c3[0];
                let m12 = c2[0] * c3[1] - c2[1] * c3[0];
                let det = c1[0] * m23 - c1[1] * m13 + c1[2] * m12;
                if det.abs() < 1e-12 {
                    continue;
                }
                let dz = c1[0] * (c2[1] * b3 - b2 * c3[1]) - c1[1] * (c2[0] * b3 - b2 * c3[0]) + b1 * m12;
                let z = dz / det;
                if z <= bz {
                    continue;
                }
                let dx = b1 * m23 - c1[1] * (b2 * c3[2] - c2[2] * b3) + c1[2] * (b2 * c3[1] - c2[1] * b3);
                let dy = c1[0] * (b2 * c3[2] - c2[2] * b3) - b1 * m13 + c1[2] * (c2[0] * b3 - b2 * c3[0]);
                let (x, y) = (dx / det, dy / det);
                let mut ok = true;
                for q in 0..nc {
                    if cs[q][0] * x + cs[q][1] * y + cs[q][2] * z < bs[q] - 1e-11 {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    bz = z;
                    best = Some(([x, y], z));
                }
            }
        }
    }
    best
}

// leaf (m == 2) global maximisation of rho by branch and bound on the 2-torus, then exact LP in the surviving cells.
fn leaf_bb(nd: &Node, wf: &[f64; MX], maxcells: usize) -> Vec<([f64; MX], f64)> {
    let n = nd.n;
    let inv_n = 1.0 / n as f64;
    let mut a1 = [0f64; MX];
    let mut a2 = [0f64; MX];
    let mut lj = [0f64; MX];
    for j in 0..n {
        a1[j] = nd.b[0][j] as f64;
        a2[j] = nd.b[1][j] as f64;
        lj[j] = (a1[j].abs() + a2[j].abs()) / wf[j];
    }
    let eval = |cx: f64, cy: f64, h: f64| -> (f64, f64) {
        let mut f = f64::INFINITY;
        let mut ub = f64::INFINITY;
        for j in 0..n {
            let mut y = cx * a1[j] + cy * a2[j];
            y -= y.round();
            let g = (y.abs() - inv_n) / wf[j];
            if g < f {
                f = g;
            }
            let u = g + h * lj[j];
            if u < ub {
                ub = u;
            }
        }
        (f, ub)
    };
    let hmin = std::env::var("YGB_HMIN").ok().map(|x| x.parse::<f64>().unwrap()).unwrap_or(1.0 / 128.0);
    let mut best = f64::NEG_INFINITY;
    let mut best_pt = (0.0f64, 0.0f64);
    let mut stack: Vec<(f64, f64, f64)> = Vec::new();
    let g0 = 8;
    let mut init: Vec<(f64, f64, f64)> = Vec::new(); // (F, x, y) of the initial grid
    for i in 0..g0 {
        for k in 0..g0 {
            let cx = (i as f64 + 0.5) / g0 as f64;
            let cy = (k as f64 + 0.5) / g0 as f64;
            let (f, _) = eval(cx, cy, 0.0);
            init.push((f, cx, cy));
            if f > best {
                best = f;
                best_pt = (cx, cy);
            }
            stack.push((cx, cy, 0.5 / g0 as f64));
        }
    }
    let mut fin: Vec<(f64, f64, f64)> = Vec::new(); // (ub, x, y)
    while let Some((cx, cy, h)) = stack.pop() {
        let (f, ub) = eval(cx, cy, h);
        if f > best {
            best = f;
            best_pt = (cx, cy);
            if std::env::var("YGB_DEBUG2").is_ok() {
                eprintln!("  new best {} at ({},{}) h={} ub={}", f, cx, cy, h, ub);
            }
        }
        if ub <= best + 1e-13 {
            continue;
        }
        if h <= hmin {
            fin.push((ub, cx, cy));
            continue;
        }
        let hh = h / 2.0;
        stack.push((cx - hh, cy - hh, hh));
        stack.push((cx + hh, cy - hh, hh));
        stack.push((cx - hh, cy + hh, hh));
        stack.push((cx + hh, cy + hh, hh));
    }
    if std::env::var("YGB_DEBUG2").is_ok() {
        eprintln!("leaf_bb: best {} fin {} init_best {:?}", best, fin.len(), init.iter().cloned().fold(f64::NEG_INFINITY, |a, b| a.max(b.0)));
        for f in fin.iter().take(5) {
            eprintln!("  fin {:?}", f);
        }
    }
    let cell_of = |x: f64, y: f64| -> [i64; MX] {
        let mut kk = [0i64; MX];
        for j in 0..n {
            kk[j] = (x * a1[j] + y * a2[j]).floor() as i64;
        }
        kk
    };
    let mut out: Vec<([f64; MX], f64)> = Vec::new();
    let mut seen: HashSet<[i64; MX]> = HashSet::new();
    let mut bestlp = f64::NEG_INFINITY;
    // always polish the incumbent's own cell first
    {
        let kk = cell_of(best_pt.0, best_pt.1);
        seen.insert(kk);
        let mut got = false;
        if let Some((t, z)) = lp_cell(nd, wf, &kk) {
            if z >= best - 1e-12 {
                let mut tp = [0f64; MX];
                tp[0] = t[0];
                tp[1] = t[1];
                out.push((tp, z));
                bestlp = z;
                got = true;
            }
        }
        if !got && best > 0.0 {
            let mut tp = [0f64; MX];
            tp[0] = best_pt.0;
            tp[1] = best_pt.1;
            out.push((tp, best));
            bestlp = best;
        }
    }
    fin.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    for (ub, x, y) in fin.iter() {
        if *ub <= bestlp {
            break;
        }
        let hh = hmin * 0.999;
        for (dx, dy) in [(0.0, 0.0), (-hh, -hh), (hh, -hh), (-hh, hh), (hh, hh)] {
            let kk = cell_of(*x + dx, *y + dy);
            if !seen.insert(kk) {
                continue;
            }
            if let Some((t, z)) = lp_cell(nd, wf, &kk) {
                if z > bestlp {
                    bestlp = z;
                }
                if z > 0.0 {
                    let mut tp = [0f64; MX];
                    tp[0] = t[0];
                    tp[1] = t[1];
                    out.push((tp, z));
                }
            }
        }
    }
    // extra balls: centres of the best other cells of the initial 8x8 grid (no LP; any alive ball is valid)
    init.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    for (f, x, y) in init.iter() {
        if out.len() >= maxcells || *f <= 0.0 {
            break;
        }
        let kk = cell_of(*x, *y);
        if !seen.insert(kk) {
            continue;
        }
        let mut tp = [0f64; MX];
        tp[0] = *x;
        tp[1] = *y;
        if std::env::var("YGB_LEAFLPX").is_ok() {
            if let Some((t, z)) = lp_cell(nd, wf, &kk) {
                if z > 0.0 {
                    tp[0] = t[0];
                    tp[1] = t[1];
                    out.push((tp, z));
                }
                continue;
            }
        }
        out.push((tp, *f));
    }
    out
}

fn propose_balls(nd: &Node, cfg: &Cfg) -> Vec<Ball> {
    let n = nd.n;
    let m = nd.m;
    let mut wf = [1f64; MX];
    for j in 0..n {
        wf[j] = (nd.wn[j] as f64 / nd.det as f64).sqrt().max(1e-12);
    }
    if m == 2 && cfg.leafbb {
        let lst = leaf_bb(nd, &wf, cfg.maxballs.max(1));
        let mut res: Vec<([f64; MX], f64)> = lst;
        res.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
        let mut chosen: Vec<([f64; MX], f64)> = Vec::new();
        let maxb = if cfg.ball_mode == 1 { 1 } else { cfg.maxballs };
        for (t, v) in res.iter() {
            if chosen.len() >= maxb {
                break;
            }
            let mut inside = false;
            for (t0, v0) in chosen.iter() {
                let mut dd = 0f64;
                for j in 0..n {
                    let mut s = 0f64;
                    for i in 0..m {
                        s += (t[i] - t0[i]) * nd.b[i][j] as f64;
                    }
                    s -= s.round();
                    dd += s * s;
                }
                if dd.sqrt() < *v0 {
                    inside = true;
                    break;
                }
            }
            if !inside {
                chosen.push((*t, *v));
            }
        }
        let mut out = Vec::new();
        for (t, _) in chosen.iter() {
            let mut tq = [0i64; MX];
            for i in 0..m {
                let q = (t[i] * (P40 as f64)).round() as i128;
                tq[i] = q.rem_euclid(P40) as i64;
            }
            let r = radius_exact(nd, &tq);
            if r > 0 {
                out.push(Ball { t: tq, r, root: false });
            }
        }
        out.sort_by(|a, b| b.r.cmp(&a.r));
        return out;
    }
    let mut seed: u64 = 0x9E3779B97F4A7C15 ^ (nd.det as u64).wrapping_mul(0x100000001B3);
    for i in 0..m {
        for x in 0..n {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(nd.b[i][x] as u64 ^ 0xABCDEF);
        }
    }
    if seed == 0 {
        seed = 88172645463325252;
    }
    let mut rng = Rng(seed);
    for _ in 0..4 {
        rng.next();
    }
    let nsamp = if m == 2 && cfg.leafsamp > 0 { cfg.leafsamp } else if cfg.ball_mode == 2 { 300 } else { 24 * m + 16 };
    let mut pts: Vec<([f64; MX], f64)> = Vec::with_capacity(nsamp);
    for _ in 0..nsamp {
        let mut t = [0f64; MX];
        for i in 0..m {
            t[i] = rng.unif();
        }
        let v = fobj(nd, &wf, &t);
        pts.push((t, v));
    }
    pts.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
    let mut res: Vec<([f64; MX], f64)> = Vec::new();
    let nst = cfg.starts.min(pts.len());
    for si in 0..nst {
        let (mut t, mut v) = pts[si];
        let mut step = 0.06f64;
        let mut fails = 0;
        let lim = 5 + 2 * m;
        while step > 1.5e-6 {
            let mut dir = [0f64; MX];
            let mut nr = 0f64;
            for i in 0..m {
                dir[i] = rng.unif() * 2.0 - 1.0;
                nr += dir[i] * dir[i];
            }
            let nr = nr.sqrt().max(1e-9);
            let mut t2 = t;
            for i in 0..m {
                t2[i] += step * dir[i] / nr;
            }
            let v2 = fobj(nd, &wf, &t2);
            if v2 > v {
                t = t2;
                v = v2;
                fails = 0;
            } else {
                fails += 1;
                if fails >= lim {
                    step *= 0.5;
                    fails = 0;
                }
            }
        }
        res.push((t, v));
    }
    if m == 2 && cfg.leaflp > 0 {
        let mut seenk: HashSet<[i64; MX]> = HashSet::new();
        let mut cand_pts: Vec<[f64; MX]> = pts.iter().map(|p| p.0).collect();
        for r in res.iter() {
            cand_pts.insert(0, r.0);
        }
        let mut nlp = 0;
        for t in cand_pts.iter() {
            let mut kk = [0i64; MX];
            for j in 0..n {
                let mut sv = 0f64;
                for i in 0..2 {
                    sv += t[i] * nd.b[i][j] as f64;
                }
                kk[j] = sv.floor() as i64;
            }
            if !seenk.insert(kk) {
                continue;
            }
            if let Some((tt, z)) = lp_cell(nd, &wf, &kk) {
                if z > 0.0 {
                    let mut tp = [0f64; MX];
                    tp[0] = tt[0];
                    tp[1] = tt[1];
                    res.push((tp, z));
                }
            }
            nlp += 1;
            if nlp >= cfg.leaflp {
                break;
            }
        }
    }
    if cfg.ball_mode == 2 {
        for p in pts.iter() {
            res.push(*p);
        }
    }
    res.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
    // greedy selection: distinct (centre not inside an earlier ball, in E-metric on the torus)
    let mut chosen: Vec<([f64; MX], f64)> = Vec::new();
    let maxb = if cfg.ball_mode == 1 { 1 } else { cfg.maxballs };
    for (t, v) in res.iter() {
        if *v <= 0.0 {
            continue;
        }
        if chosen.len() >= maxb {
            break;
        }
        let mut inside = false;
        for (t0, v0) in chosen.iter() {
            // E-distance squared between points t and t0: delta in coordinates wrapped; use x-space distance
            let mut dd = 0f64;
            for j in 0..n {
                let mut s = 0f64;
                for i in 0..m {
                    s += (t[i] - t0[i]) * nd.b[i][j] as f64;
                }
                s -= s.round();
                dd += s * s;
            }
            if dd.sqrt() < *v0 {
                inside = true;
                break;
            }
        }
        if !inside {
            chosen.push((*t, *v));
        }
    }
    let mut out = Vec::new();
    for (t, _) in chosen.iter() {
        let mut tq = [0i64; MX];
        for i in 0..m {
            let q = (t[i] * (P40 as f64)).round() as i128;
            tq[i] = q.rem_euclid(P40) as i64;
        }
        let r = radius_exact(nd, &tq);
        if r > 0 {
            out.push(Ball { t: tq, r, root: false });
        }
    }
    out.sort_by(|a, b| b.r.cmp(&a.r));
    out
}

fn root_node(n: usize) -> Node {
    let mut b = [[0i64; MX]; MX];
    let mut d = [[0i64; MX]; MX];
    for i in 0..n {
        b[i][i] = 1;
        d[i][i] = 1;
    }
    let mut nd = finish_node(n, 0, b, d, n, 1);
    let mut t = [0i64; MX];
    for i in 0..n {
        t[i] = (P40 / 2) as i64;
    }
    nd.balls.push(Ball { t, r: 0, root: true });
    nd
}

fn pow(a: i128, e: usize) -> i128 {
    let mut r = 1i128;
    for _ in 0..e {
        r *= a;
    }
    r
}

// (S) for child c of node p (depth k), given N = c^T adj c. returns true if the child SURVIVES this ball.
fn s_survives(p: &Node, ball: &Ball, c: &[i64; MX], nn: i128) -> bool {
    let n = p.n;
    let k = p.k;
    let tt = n - k - 2; // C_{n-k-2}
    let mut s = 0i128;
    for i in 0..p.m {
        s += c[i] as i128 * ball.t[i] as i128;
    }
    let dist = dist40(s);
    let u = (dist + 1023) >> 10; // ceil to multiple of 2^-30
    let p3 = pow(3, tt);
    let q = pow(4, tt) - pow(3, tt);
    if ball.root {
        // rho^2 = a/b, a=(n-2)^2, b=4 n^2 ; condition (a N 2^60 - u^2 D b) 3^t < b D 2^60 (4^t-3^t)
        let a = ((n - 2) * (n - 2)) as i128;
        let bb = (4 * n * n) as i128;
        let lhs = (a * nn * (1i128 << 60) - u * u * p.det * bb) * p3;
        let rhs = bb * p.det * (1i128 << 60) * q;
        lhs < rhs
    } else {
        let r = ball.r;
        let lhs = (r * r * nn - u * u * p.det) * p3;
        let rhs = p.det * (1i128 << 60) * q;
        lhs < rhs
    }
}

fn r_ok(p: &Node, nn: i128) -> bool {
    if p.k == 0 {
        return true;
    }
    4 * nn * p.dpar >= 3 * p.det * p.det
}

fn quad_n(p: &Node, c: &[i64; MX]) -> i128 {
    let mut s = 0i128;
    for i in 0..p.m {
        if c[i] == 0 {
            continue;
        }
        for j in 0..p.m {
            if c[j] == 0 {
                continue;
            }
            s += c[i] as i128 * p.adj[i][j] * c[j] as i128;
        }
    }
    s
}

fn enum_rec<F: FnMut(&[i64; MX])>(chol: &[[f64; MX]; MX], m: usize, i: usize, bd: f64, c: &mut [i64; MX], z: &mut [f64; MX], acc: f64, allzero: bool, f: &mut F) {
    if i == m {
        if !allzero {
            f(c);
        }
        return;
    }
    let mut mu = 0f64;
    for j in 0..i {
        mu += chol[i][j] * z[j];
    }
    let rem = bd - acc;
    if rem <= 0.0 {
        return;
    }
    let rad = chol[i][i] * rem.sqrt() * (1.0 + 1e-9) + 1e-9;
    let mut lo = (mu - rad).ceil() as i64;
    let hi = (mu + rad).floor() as i64;
    if allzero && lo < 0 {
        lo = 0;
    }
    let mut ci = lo;
    while ci <= hi {
        c[i] = ci;
        let zi = (ci as f64 - mu) / chol[i][i];
        z[i] = zi;
        enum_rec(chol, m, i + 1, bd, c, z, acc + zi * zi, allzero && ci == 0, f);
        ci += 1;
    }
    c[i] = 0;
}

fn cvals(t: usize) -> f64 {
    // C_t = sum_{s<t} (4/3)^s
    let mut s = 0f64;
    let mut p = 1f64;
    for _ in 0..t {
        s += p;
        p *= 4.0 / 3.0;
    }
    s
}

// ---------- canonical form of L2 under Stab(+-h1) ----------
fn canon_l2(h1: &V, h2: &V, n: usize) -> Vec<(i64, i64)> {
    let mut cols: Vec<(i64, i64)> = Vec::with_capacity(n);
    for j in 0..n {
        let (mut p, mut q) = (h1[j], h2[j]);
        if p < 0 {
            p = -p;
            q = -q;
        }
        if p == 0 && q < 0 {
            q = -q;
        }
        cols.push((p, q));
    }
    let mut best: Option<Vec<(i64, i64)>> = None;
    for s in [1i64, -1] {
        for &(pj, qj) in cols.iter() {
            if pj <= 0 {
                continue;
            }
            let a = -((s * qj).div_euclid(pj));
            let mut nw: Vec<(i64, i64)> = cols.iter().map(|&(p, q)| if p == 0 { (0, q) } else { (p, s * q + a * p) }).collect();
            nw.sort();
            if best.is_none() || nw < *best.as_ref().unwrap() {
                best = Some(nw);
            }
        }
    }
    best.unwrap()
}

// ---------- ML test for lines ----------
fn ml_below(vabs: &[i64], n: usize) -> bool {
    // true iff ML(v) < 1/n.  witness search at times a/q, q<=60, then Lemma 2.1 (times m/(u+w))
    let nn = n as i64;
    for q in 2..=60i64 {
        for a in 1..q {
            let mut ok = true;
            for &v in vabs {
                let r = (v * a) % q;
                if nn * r.min(q - r) < q {
                    ok = false;
                    break;
                }
            }
            if ok {
                return false;
            }
        }
    }
    // Lemma 2.1: ML >= 1/n iff exists time m/L, L=u+w, with all dists >= 1/n
    let mut seenl: HashSet<i64> = HashSet::new();
    for i in 0..vabs.len() {
        for j in i..vabs.len() {
            let l = vabs[i] + vabs[j];
            if !seenl.insert(l) {
                continue;
            }
            for mm in 1..l {
                let mut ok = true;
                for &v in vabs {
                    let r = ((v as i128 * mm as i128) % l as i128) as i64;
                    if nn * r.min(l - r) < l {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return false;
                }
            }
        }
    }
    true
}

// ---------- HNF for lattice canonical form ----------
fn hnf(mut a: Vec<Vec<i64>>, n: usize) -> Vec<Vec<i64>> {
    let rows = a.len();
    let mut r = 0;
    for col in 0..n {
        if r >= rows {
            break;
        }
        loop {
            let mut piv: Option<usize> = None;
            for i in r..rows {
                if a[i][col] != 0 && (piv.is_none() || a[i][col].abs() < a[piv.unwrap()][col].abs()) {
                    piv = Some(i);
                }
            }
            let p = match piv {
                None => break,
                Some(p) => p,
            };
            a.swap(r, p);
            let mut done = true;
            for i in r + 1..rows {
                if a[i][col] != 0 {
                    let q = a[i][col] / a[r][col];
                    for x in 0..n {
                        let t = a[r][x];
                        a[i][x] -= q * t;
                    }
                    if a[i][col] != 0 {
                        done = false;
                    }
                }
            }
            if done {
                break;
            }
        }
        if a[r][col] != 0 {
            if a[r][col] < 0 {
                for x in 0..n {
                    a[r][x] = -a[r][x];
                }
            }
            for i in 0..r {
                let q = a[i][col].div_euclid(a[r][col]);
                if q != 0 {
                    for x in 0..n {
                        let t = a[r][x];
                        a[i][x] -= q * t;
                    }
                }
            }
            r += 1;
        }
    }
    a.truncate(r);
    a
}

fn perms(n: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur: Vec<usize> = (0..n).collect();
    fn rec(k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k == cur.len() {
            out.push(cur.clone());
            return;
        }
        for i in k..cur.len() {
            cur.swap(k, i);
            rec(k + 1, cur, out);
            cur.swap(k, i);
        }
    }
    rec(0, &mut cur, &mut out);
    out
}

fn canon_lattice(rows: &Vec<Vec<i64>>, n: usize, ps: &Vec<Vec<usize>>) -> Vec<Vec<i64>> {
    let mut best: Option<Vec<Vec<i64>>> = None;
    for p in ps.iter() {
        for sg in 0..(1usize << n) {
            let mut nr: Vec<Vec<i64>> = Vec::new();
            for r in rows.iter() {
                let mut x = vec![0i64; n];
                for j in 0..n {
                    let s = if (sg >> j) & 1 == 1 { -1 } else { 1 };
                    x[j] = s * r[p[j]];
                }
                nr.push(x);
            }
            let h = hnf(nr, n);
            if best.is_none() || h < *best.as_ref().unwrap() {
                best = Some(h);
            }
        }
    }
    best.unwrap()
}


fn brute_canon_l2(h1: &V, h2: &V, n: usize, ps: &Vec<Vec<usize>>) -> Vec<Vec<i64>> {
    let mut best: Option<Vec<Vec<i64>>> = None;
    for p in ps.iter() {
        for sg in 0..(1usize << n) {
            // g: x_j -> s_j x_{p[j]} ; require g h1 = +-h1
            let g1: Vec<i64> = (0..n).map(|j| (if (sg >> j) & 1 == 1 { -1 } else { 1 }) * h1[p[j]]).collect();
            let plus = (0..n).all(|j| g1[j] == h1[j]);
            let minus = (0..n).all(|j| g1[j] == -h1[j]);
            if !plus && !minus {
                continue;
            }
            let g2: Vec<i64> = (0..n).map(|j| (if (sg >> j) & 1 == 1 { -1 } else { 1 }) * h2[p[j]]).collect();
            let h = hnf(vec![g1, g2], n);
            if best.is_none() || h < *best.as_ref().unwrap() {
                best = Some(h);
            }
        }
    }
    best.unwrap()
}

// ---------- statistics ----------
impl Default for Stats {
    fn default() -> Self {
        Stats { depth_nodes: [0; 8], enum_cands: [0; 8], passed_rs: [0; 8], ball_total: 0, ball_hist: [0; 12], crit: 0, crit_forms: Vec::new(), cand: 0, cand_s: [0; 12], lines_s: [0; 12], lines: 0, lines_nz_distinct: 0, found_set: HashSet::new(), found_lines_ml: 0, errors: Vec::new(), leaves_with_ball: 0, no_ball_nonleaf: 0, rsum: 0, nleaf_stage: 0, tm: [0; 5], x: [0; 48], cur_rep: 0, cur_par_cyl: false, rep_mass: HashMap::new(), top_leaves: Vec::new() }
    }
}
#[derive(Clone)]
struct Stats {
    depth_nodes: [u64; 8], // nodes with a ball at depth index
    enum_cands: [u64; 8],  // enumerated vectors c with exact (R)&(S) tests performed, per parent depth
    passed_rs: [u64; 8],   // children passing (R),(S) (before admissibility), per parent depth
    ball_total: u64,
    ball_hist: [u64; 12],
    crit: u64,
    crit_forms: Vec<Vec<Vec<i64>>>, // Lambda bases of critical leaves
    cand: u64,
    cand_s: [u64; 12],
    lines_s: [u64; 12],
    lines: u64,
    lines_nz_distinct: u64,
    found_set: HashSet<Vec<i64>>,
    found_lines_ml: u64,
    errors: Vec<String>,
    leaves_with_ball: u64,
    no_ball_nonleaf: u64,
    rsum: u128,
    nleaf_stage: u64,
    tm: [u64; 5],
    x: [u64; 48],
    cur_rep: usize,
    cur_par_cyl: bool,
    rep_mass: HashMap<usize, [u64; 6]>,
    top_leaves: Vec<(u64, u64, Vec<i64>, usize)>,
}

fn is_cyl(nd: &Node) -> Option<usize> {
    let n = nd.n;
    for j in 0..n {
        let mut ok = true;
        for x in 0..n {
            let mut s = 0i64;
            for i in 0..nd.m {
                s += nd.d[i][j] * nd.b[i][x];
            }
            if s != (if x == j { 1 } else { 0 }) {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(j);
        }
    }
    None
}

fn sieve_p(v: &[i64], n: usize) -> bool {
    for j in 0..n {
        let mut g = 0;
        for i in 0..n {
            if i != j {
                g = gcd(g, v[i]);
            }
        }
        if g != 1 {
            return false;
        }
    }
    true
}

fn sieve_q(v: &[i64], n: usize) -> bool {
    for mask in 1u32..((1u32 << n) - 1) {
        let mut g = 0;
        for i in 0..n {
            if (mask >> i) & 1 == 1 {
                g = gcd(g, v[i]);
            }
        }
        if g < 2 {
            continue;
        }
        let mut s = 0f64;
        for r in 0..n {
            if (mask >> r) & 1 == 0 {
                let gr = g / gcd(g, v[r]);
                s += ((gr + 2) / 3) as f64 / gr as f64;
            }
        }
        if s < 1.0 - 1e-12 {
            return false;
        }
    }
    true
}

fn survivors(nd: &Node, st: &mut Stats) -> Vec<[i64; MX]> {
    let tm0 = Instant::now();
    let n = nd.n;
    let k = nd.k;
    let rho_max_f = if nd.balls.iter().any(|b| b.root) {
        (n as f64 - 2.0) / (2.0 * n as f64)
    } else {
        nd.balls.iter().map(|b| b.r).max().unwrap() as f64 / (1u64 << 30) as f64
    };
    let bd = cvals(n - k - 1) / (4.0 * rho_max_f * rho_max_f) * (1.0 + 1e-9);
    let mut c = [0i64; MX];
    let mut z = [0f64; MX];
    let mut surv: Vec<[i64; MX]> = Vec::new();
    let mut tot_enum = 0u64;
    let (mut xr, mut xs, mut xmax) = (0u64, 0u64, 0u64);
    let (mut xu, mut xk1, mut xk2) = (0u64, 0u64, 0u64);
    let kzmode = envu("YGB_KZ");
    let umode = envu("YGB_U");
    let jset = if umode > 0 && nd.k >= 2 { free_coords(nd) } else { Vec::new() };
    let mut imax = 0;
    for (i, b) in nd.balls.iter().enumerate() {
        if b.r > nd.balls[imax].r {
            imax = i;
        }
    }
    {
        let mut f = |cc: &[i64; MX]| {
            let mut g = 0;
            for i in 0..nd.m {
                g = gcd(g, cc[i]);
            }
            if g != 1 {
                return;
            }
            tot_enum += 1;
            let nn = quad_n(nd, cc);
            if !r_ok(nd, nn) {
                xr += 1;
                return;
            }
            if umode > 0 && !u_keep(nd, cc, &jset) {
                xu += 1;
                return;
            }
            if kzmode > 0 {
                let lv = kz_level(nd, cc);
                if lv == 1 || (lv == 2 && kzmode == 2) {
                    if lv == 1 { xk1 += 1; } else { xk2 += 1; }
                    return;
                }
            }
            if !s_survives(nd, &nd.balls[imax], cc, nn) {
                xmax += 1;
                return;
            }
            for b in nd.balls.iter() {
                if !s_survives(nd, b, cc, nn) {
                    xs += 1;
                    return;
                }
            }
            surv.push(*cc);
        };
        enum_rec(&nd.chol, nd.m, 0, bd, &mut c, &mut z, 0.0, true, &mut f);
    }
    if nd.m == 4 {
        st.x[44] += tot_enum;
        st.x[45] += xr;
        st.x[46] += xk1;
        st.x[47] += xmax + xs;
    }
    if nd.m == 3 {
        let cyl = is_cyl(nd).is_some();
        st.cur_par_cyl = cyl;
        st.x[0] += tot_enum;
        st.x[1] += xr;
        st.x[5] += xmax;
        st.x[2] += xs;
        st.x[3] += surv.len() as u64;
        st.x[6] += 1;
        if cyl {
            st.x[7] += 1;
            st.x[8] += tot_enum;
        }
        st.x[35] += xk1;
        st.x[36] += xk2;
        st.x[37] += xu;
        if tot_enum == xr {
            st.x[33] += 1; // depth-3 node with empty shell (all enumerated fail R)
        }
        if surv.is_empty() {
            st.x[34] += 1;
        }
        st.rep_mass.entry(st.cur_rep).or_insert([0; 6])[5] += tot_enum - xr;
        let cr = st.cur_rep;
        st.rep_mass.entry(cr).or_insert([0; 6])[0] += tot_enum;
    }
    st.enum_cands[k] += tot_enum;
    st.passed_rs[k] += surv.len() as u64;
    st.tm[0] += tm0.elapsed().as_nanos() as u64;
    surv
}

fn process_child(nd: &Node, cc: &[i64; MX], cfg: &Cfg, st: &mut Stats) {
    let n = nd.n;
    let tm0 = Instant::now();
    let (mut ch, _h) = make_child(nd, cc);
    if !admissible(&ch) {
        st.tm[1] += tm0.elapsed().as_nanos() as u64;
        return;
    }
    let tm1 = Instant::now();
    st.tm[1] += (tm1 - tm0).as_nanos() as u64;
    ch.balls = propose_balls(&ch, cfg);
    st.tm[if ch.m == 2 { 3 } else { 2 }] += tm1.elapsed().as_nanos() as u64;
    if ch.balls.is_empty() {
        if ch.m == 2 {
            st.crit += 1;
            let cr = st.cur_rep;
            st.rep_mass.entry(cr).or_insert([0; 6])[3] += 1;
            let mut rows = Vec::new();
            for i in 0..2 {
                rows.push(ch.b[i][..n].to_vec());
            }
            if std::env::var("YGB_DEBUG").is_ok() {
                eprintln!("CRITICAL LEAF rows {:?} wn {:?} det {}", rows, &ch.wn[..n], ch.det);
            }
            st.crit_forms.push(rows);
        } else {
            st.no_ball_nonleaf += 1;
            st.errors.push(format!("node without ball at depth {} (n={})", ch.k, n));
        }
        return;
    }
    st.depth_nodes[ch.k] += 1;
    st.ball_total += ch.balls.len() as u64;
    st.ball_hist[ch.balls.len().min(11)] += 1;
    if ch.m == 2 {
        st.leaves_with_ball += 1;
    }
    expand(&ch, cfg, st);
}

fn expand(nd: &Node, cfg: &Cfg, st: &mut Stats) {
    if nd.m == 2 {
        leaf_stage(nd, cfg, st);
        return;
    }
    let surv = survivors(nd, st);
    for cc in surv.iter() {
        process_child(nd, cc, cfg, st);
    }
}

const SHR: [f64; 12] = [0.0, 1e-7, 2e-7, 3e-7, 4e-7, 5e-7, 6e-7, 7e-7, 8e-7, 9e-7, 1e-6, 1e-5];

fn leaf_stage(nd: &Node, cfg: &Cfg, st: &mut Stats) {
    let tm0 = Instant::now();
    leaf_stage_inner(nd, cfg, st);
    st.tm[4] += tm0.elapsed().as_nanos() as u64;
}

fn leaf_stage_inner(nd: &Node, cfg: &Cfg, st: &mut Stats) {
    // nd.m == 2, has balls. candidates: primitive c up to sign with (R) and 4 r^2 N < D 2^60 (largest ball),
    // counted for the exact maximal radius and for radii shrunk by the relative amounts in SHR.
    let n = nd.n;
    let rmax0 = nd.balls.iter().map(|b| b.r).max().unwrap();
    st.rsum += rmax0 as u128;
    st.nleaf_stage += 1;
    let mut rs = [0i128; 12];
    for k in 0..12 {
        rs[k] = ((rmax0 as f64) * (1.0 - SHR[k])) as i128;
    }
    let rho = rs[11] as f64 / (1u64 << 30) as f64;
    let bd = 1.0 / (4.0 * rho * rho) * (1.0 + 1e-9);
    let mut c = [0i64; MX];
    let mut z = [0f64; MX];
    let mut found: Vec<([i64; MX], [bool; 12], bool)> = Vec::new();
    let (mut lu, mut lk1, mut lk2) = (0u64, 0u64, 0u64);
    let kzmode = envu("YGB_KZ");
    let umode = envu("YGB_U");
    let jset = if umode > 0 { free_coords(nd) } else { Vec::new() };
    {
        let mut f = |cc: &[i64; MX]| {
            if gcd(cc[0], cc[1]) != 1 {
                return;
            }
            let nn = quad_n(nd, cc);
            if !r_ok(nd, nn) {
                return;
            }
            let mut inb = [false; 12];
            for k in 0..12 {
                inb[k] = 4 * rs[k] * rs[k] * nn < nd.det * (1i128 << 60);
            }
            if !inb[11] {
                return;
            }
            if umode > 0 && !u_keep(nd, cc, &jset) {
                if inb[0] { lu += 1; }
                return;
            }
            if kzmode > 0 {
                let lv = kz_level(nd, cc);
                if lv == 1 || (lv == 2 && kzmode == 2) {
                    if inb[0] { if lv == 1 { lk1 += 1; } else { lk2 += 1; } }
                    return;
                }
            }
            let mut is_line = true;
            for b in nd.balls.iter() {
                if !s_survives(nd, b, cc, nn) {
                    is_line = false;
                    break;
                }
            }
            found.push((*cc, inb, is_line));
        };
        enum_rec(&nd.chol, 2, 0, bd, &mut c, &mut z, 0.0, true, &mut f);
    }
    let _ = cfg;
    st.x[38] += lu;
    st.x[39] += lk1;
    st.x[40] += lk2;
    {
        let ncand = found.iter().filter(|f| f.1[0]).count() as u64;
        let nline = found.iter().filter(|f| f.1[0] && f.2).count() as u64;
        let cyl = is_cyl(nd);
        st.x[9] += 1;
        if ncand == 0 {
            st.x[10] += 1;
        }
        let bk = if ncand == 0 { 0 } else if ncand <= 10 { 1 } else if ncand <= 100 { 2 } else if ncand <= 1000 { 3 } else { 4 };
        st.x[20 + bk] += 1;
        st.x[25 + bk] += ncand;
        st.x[12] += ncand;
        if cyl.is_some() {
            st.x[11] += 1;
            st.x[13] += ncand;
        }
        if st.cur_par_cyl {
            st.x[17] += 1;
            st.x[18] += ncand;
        }
        let cr = st.cur_rep;
        let e = st.rep_mass.entry(cr).or_insert([0; 6]);
        e[1] += 1;
        e[2] += ncand;
        e[4] += nline;
        if ncand > 300 {
            let mut rows: Vec<i64> = Vec::new();
            for i in 0..2 {
                rows.extend_from_slice(&nd.b[i][..n]);
            }
            st.top_leaves.push((ncand, nline, rows, cr));
            if st.top_leaves.len() > 400 {
                st.top_leaves.sort_by(|a, b| b.0.cmp(&a.0));
                st.top_leaves.truncate(200);
            }
        }
        let cell = if ncand > 0 {
            let mut im = 0;
            for (i, b) in nd.balls.iter().enumerate() {
                if b.r > nd.balls[im].r {
                    im = i;
                }
            }
            let sc = (1u64 << 40) as f64;
            alive_cell(nd, [nd.balls[im].t[0] as f64 / sc, nd.balls[im].t[1] as f64 / sc])
        } else {
            Vec::new()
        };
        if ncand > 0 && cell.len() < 3 {
            st.x[43] += 1;
        }
        for (cc, inb, is_line) in found.iter() {
            if !inb[0] {
                continue;
            }
            if cell.len() >= 3 {
                let mut lo = f64::MAX;
                let mut hi = f64::MIN;
                for p in cell.iter() {
                    let val = cc[0] as f64 * p[0] + cc[1] as f64 * p[1];
                    lo = lo.min(val);
                    hi = hi.max(val);
                }
                if hi - lo < 1.0 {
                    st.x[41] += 1;
                    if lo.ceil() > hi {
                        st.x[42] += 1;
                    }
                }
            }
            let mut v = [0i64; MX];
            for x in 0..n {
                v[x] = (-cc[1] * nd.b[0][x] + cc[0] * nd.b[1][x]).abs();
            }
            let mut av: Vec<i64> = v[..n].to_vec();
            av.sort();
            let nzd = av[0] != 0 && (1..n).all(|i| av[i] != av[i - 1]);
            let pp = sieve_p(&v[..n], n);
            if cyl.is_some() && pp {
                st.x[14] += 1;
            }
            if nzd {
                st.x[15] += 1;
            }
            if nzd && pp {
                st.x[16] += 1;
                if sieve_q(&v[..n], n) {
                    st.x[19] += 1;
                }
            }
            if *is_line {
                st.x[30] += 1;
                if nzd && pp {
                    st.x[31] += 1;
                    if sieve_q(&v[..n], n) {
                        st.x[32] += 1;
                    }
                }
            }
        }
    }
    for (cc, inb, is_line) in found.iter() {
        for k in 0..12 {
            if inb[k] {
                st.cand_s[k] += 1;
                if *is_line {
                    st.lines_s[k] += 1;
                }
            }
        }
        if inb[0] {
            st.cand += 1;
        }
        if !*is_line {
            continue;
        }
        if inb[0] {
            st.lines += 1;
        }
        // v = -c2 b1 + c1 b2
        let mut v = [0i64; MX];
        for x in 0..n {
            v[x] = -cc[1] * nd.b[0][x] + cc[0] * nd.b[1][x];
        }
        let mut av: Vec<i64> = v[..n].iter().map(|x| x.abs()).collect();
        if av.iter().any(|&x| x == 0) {
            continue;
        }
        av.sort();
        let mut dup = false;
        for i in 1..n {
            if av[i] == av[i - 1] {
                dup = true;
            }
        }
        if dup {
            continue;
        }
        st.lines_nz_distinct += 1;
        if ml_below(&av, n) {
            st.found_lines_ml += 1;
            st.found_set.insert(av);
        }
    }
}

fn merge(a: &mut Stats, b: Stats) {
    for i in 0..8 {
        a.depth_nodes[i] += b.depth_nodes[i];
        a.enum_cands[i] += b.enum_cands[i];
        a.passed_rs[i] += b.passed_rs[i];
    }
    for i in 0..12 {
        a.ball_hist[i] += b.ball_hist[i];
    }
    a.ball_total += b.ball_total;
    a.crit += b.crit;
    a.crit_forms.extend(b.crit_forms);
    a.cand += b.cand;
    for i in 0..12 {
        a.cand_s[i] += b.cand_s[i];
        a.lines_s[i] += b.lines_s[i];
    }
    a.lines += b.lines;
    a.lines_nz_distinct += b.lines_nz_distinct;
    a.found_lines_ml += b.found_lines_ml;
    a.found_set.extend(b.found_set);
    a.errors.extend(b.errors);
    a.leaves_with_ball += b.leaves_with_ball;
    a.no_ball_nonleaf += b.no_ball_nonleaf;
    for i in 0..5 {
        a.tm[i] += b.tm[i];
    }
    a.rsum += b.rsum;
    a.nleaf_stage += b.nleaf_stage;
    for i in 0..48 {
        a.x[i] += b.x[i];
    }
    a.top_leaves.extend(b.top_leaves.iter().cloned());
    for (k, v) in b.rep_mass.iter() {
        let e = a.rep_mass.entry(*k).or_insert([0; 6]);
        for i in 0..6 {
            e[i] += v[i];
        }
    }
}

fn peak_rss_mb() -> f64 {
    // macOS: getrusage via /usr/bin/time not available inline; use ps for own pid
    let pid = std::process::id();
    let out = std::process::Command::new("ps").args(["-o", "rss=", "-p", &pid.to_string()]).output();
    match out {
        Ok(o) => String::from_utf8_lossy(&o.stdout).trim().parse::<f64>().unwrap_or(0.0) / 1024.0,
        Err(_) => 0.0,
    }
}


fn test_chain(vs: &Vec<i64>, cfg: &Cfg) {
    let n = vs.len();
    // brute-force flag
    let bnd: i64 = if n <= 4 { 30 } else if n == 5 { 12 } else { 8 };
    let mut rel: Vec<Vec<i64>> = Vec::new();
    let mut cur = vec![-bnd; n];
    loop {
        let dot: i64 = (0..n).map(|i| cur[i] * vs[i]).sum();
        if dot == 0 && cur.iter().any(|&x| x != 0) {
            rel.push(cur.clone());
        }
        let mut i = 0;
        loop {
            if i == n { break; }
            cur[i] += 1;
            if cur[i] > bnd { cur[i] = -bnd; i += 1; } else { break; }
        }
        if i == n { break; }
    }
    // flag: successive shortest projection mod span
    let mut flag: Vec<Vec<i64>> = Vec::new();
    for k in 0..n - 1 {
        // orthogonal projections: compute GS of flag
        let mut ortho: Vec<Vec<f64>> = Vec::new();
        for h in flag.iter() {
            let mut o: Vec<f64> = h.iter().map(|&x| x as f64).collect();
            for p in ortho.iter() {
                let dp: f64 = o.iter().zip(p.iter()).map(|(a, b)| a * b).sum();
                let pp: f64 = p.iter().map(|a| a * a).sum();
                for x in 0..n { o[x] -= dp / pp * p[x]; }
            }
            ortho.push(o);
        }
        let mut best: Option<(f64, Vec<i64>)> = None;
        for h in rel.iter() {
            let mut o: Vec<f64> = h.iter().map(|&x| x as f64).collect();
            for p in ortho.iter() {
                let dp: f64 = o.iter().zip(p.iter()).map(|(a, b)| a * b).sum();
                let pp: f64 = p.iter().map(|a| a * a).sum();
                for x in 0..n { o[x] -= dp / pp * p[x]; }
            }
            let nn: f64 = o.iter().map(|a| a * a).sum();
            if nn < 1e-9 { continue; }
            if best.is_none() || nn < best.as_ref().unwrap().0 - 1e-9 { best = Some((nn, h.clone())); }
        }
        let (nn, h) = best.unwrap();
        println!("flag h{} = {:?}  m={:.4}", k + 1, h, nn);
        flag.push(h);
    }
    // transform so that h1 is nonneg descending: signs and permutation
    let h1 = flag[0].clone();
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&a, &b| h1[b].abs().cmp(&h1[a].abs()));
    let tf = |h: &Vec<i64>| -> Vec<i64> { (0..n).map(|j| { let s = if h1[idx[j]] < 0 { -1 } else { 1 }; s * h[idx[j]] }).collect() };
    let fl2: Vec<Vec<i64>> = flag.iter().map(|h| tf(h)).collect();
    println!("transformed flag {:?}", fl2);
    let mut node = root_node(n);
    for k in 0..n - 2 {
        let h = &fl2[k];
        let mut c = [0i64; MX];
        for i in 0..node.m {
            c[i] = (0..n).map(|x| h[x] * node.b[i][x]).sum();
        }
        let nn = quad_n(&node, &c);
        let rok = r_ok(&node, nn);
        println!("depth {} c={:?} N={} D={} m={:.4} R={}", k, &c[..node.m], nn, node.det, nn as f64 / node.det as f64, rok);
        for (bi, b) in node.balls.iter().enumerate() {
            println!("   ball {} r={} survives={}", bi, b.r, s_survives(&node, b, &c, nn));
        }
        let (mut ch, _) = make_child(&node, &c);
        println!("   admissible {}", admissible(&ch));
        ch.balls = propose_balls(&ch, cfg);
        println!("   child balls {}", ch.balls.len());
        node = ch;
    }
    // final: line v
    let mut c = [0i64; MX];
    let h = &fl2[n - 2];
    for i in 0..node.m { c[i] = (0..n).map(|x| h[x] * node.b[i][x]).sum(); }
    let nn = quad_n(&node, &c);
    println!("leaf: c={:?} N={} D={} m={:.4} R={} balls={}", &c[..2], nn, node.det, nn as f64 / node.det as f64, r_ok(&node, nn), node.balls.len());
    for (bi, b) in node.balls.iter().enumerate() {
        println!("   ball {} r={} rho={:.4} survives={} bound4r2N<D2^60: {}", bi, b.r, b.r as f64/1073741824.0, s_survives(&node, b, &c, nn), 4 * b.r * b.r * nn < node.det * (1i128 << 60));
    }
}


// validation of kz_level and r_ok on true (brute-force) flags: every level must return 0 / true
fn kzcheck(n: usize, bmax: i64, bnd: i64) {
    let mut tuples: Vec<Vec<i64>> = Vec::new();
    fn rec(n: usize, bmax: i64, cur: &mut Vec<i64>, out: &mut Vec<Vec<i64>>) {
        if cur.len() == n {
            if gcd_all(cur) == 1 {
                out.push(cur.clone());
            }
            return;
        }
        let lo = cur.last().map(|x| x + 1).unwrap_or(1);
        for x in lo..=bmax {
            cur.push(x);
            rec(n, bmax, cur, out);
            cur.pop();
        }
    }
    rec(n, bmax, &mut Vec::new(), &mut tuples);
    let (mut tested, mut viol, mut rfail, mut levels) = (0u64, 0u64, 0u64, 0u64);
    for vs in tuples.iter() {
        let mut rel: Vec<Vec<i64>> = Vec::new();
        let mut cur = vec![-bnd; n];
        loop {
            let dot: i64 = (0..n).map(|i| cur[i] * vs[i]).sum();
            if dot == 0 && cur.iter().any(|&x| x != 0) {
                rel.push(cur.clone());
            }
            let mut i = 0;
            loop {
                if i == n { break; }
                cur[i] += 1;
                if cur[i] > bnd { cur[i] = -bnd; i += 1; } else { break; }
            }
            if i == n { break; }
        }
        let mut flag: Vec<Vec<i64>> = Vec::new();
        let mut okflag = true;
        for _k in 0..n - 1 {
            let mut ortho: Vec<Vec<f64>> = Vec::new();
            for h in flag.iter() {
                let mut o: Vec<f64> = h.iter().map(|&x| x as f64).collect();
                for p in ortho.iter() {
                    let dp: f64 = o.iter().zip(p.iter()).map(|(a, b)| a * b).sum();
                    let pp: f64 = p.iter().map(|a| a * a).sum();
                    for x in 0..n { o[x] -= dp / pp * p[x]; }
                }
                ortho.push(o);
            }
            let mut best: Option<(f64, Vec<i64>)> = None;
            for h in rel.iter() {
                let mut o: Vec<f64> = h.iter().map(|&x| x as f64).collect();
                for p in ortho.iter() {
                    let dp: f64 = o.iter().zip(p.iter()).map(|(a, b)| a * b).sum();
                    let pp: f64 = p.iter().map(|a| a * a).sum();
                    for x in 0..n { o[x] -= dp / pp * p[x]; }
                }
                let nn: f64 = o.iter().map(|a| a * a).sum();
                if nn < 1e-9 { continue; }
                if best.is_none() || nn < best.as_ref().unwrap().0 - 1e-9 { best = Some((nn, h.clone())); }
            }
            match best {
                Some((_, h)) => flag.push(h),
                None => { okflag = false; break; }
            }
        }
        if !okflag { continue; }
        tested += 1;
        let mut node = root_node(n);
        for k in 0..n - 1 {
            let h = &flag[k];
            let mut c = [0i64; MX];
            for i in 0..node.m {
                c[i] = (0..n).map(|x| h[x] * node.b[i][x]).sum();
            }
            let mut g = 0;
            for i in 0..node.m { g = gcd(g, c[i]); }
            if g != 1 { break; }
            let nn = quad_n(&node, &c);
            levels += 1;
            if !r_ok(&node, nn) { rfail += 1; }
            let lv = kz_level(&node, &c);
            if lv != 0 {
                viol += 1;
                if viol <= 5 { println!("VIOLATION v={:?} depth {} level {} flag {:?}", vs, k, lv, flag); }
            }
            if k < n - 2 {
                let (ch, _) = make_child(&node, &c);
                node = ch;
            }
        }
    }
    println!("KZCHECK n={} bmax={} tuples {} tested {} levels {} r_fail {} kz_violations {}", n, bmax, tuples.len(), tested, levels, rfail, viol);
}

fn gcd_all(v: &[i64]) -> i64 {
    let mut g = 0;
    for &x in v {
        g = gcd(g, x);
    }
    g
}

fn classify(bf: i64, bb: i64) {
    let sporadic: Vec<Vec<i64>> = vec![
        vec![1, 2, 5, 6, 7, 8], vec![2, 5, 6, 8, 10, 11], vec![1, 4, 5, 6, 7, 22], vec![1, 2, 3, 5, 8, 18], vec![2, 3, 5, 6, 8, 11],
        vec![2, 5, 6, 7, 8, 11], vec![1, 3, 4, 5, 18, 46], vec![1, 3, 4, 5, 7, 24], vec![1, 4, 5, 6, 7, 33],
    ];
    let mut fam: HashMap<Vec<i64>, u8> = HashMap::new(); // bitmask: 1=UA, 2=UB, 4=UC, 8=sporadic
    let mut s = 1;
    while 6 * s <= bf {
        let mut v = vec![1, 2, 3, 4, 5, 6 * s];
        v.sort();
        *fam.entry(v).or_insert(0) |= 1;
        let mut v = vec![1, 3, 4, 5, 9, 6 * s];
        v.sort();
        *fam.entry(v).or_insert(0) |= 2;
        s += 1;
    }
    let mut cset = 0usize;
    for a in -bf..=bf {
        for b in -bf..=bf {
            if a == 0 || b == 0 || gcd(a, b) != 1 {
                continue;
            }
            let w = [a, b, a + b, 2 * a + b, 3 * a + b, 3 * a + 2 * b];
            if w.iter().any(|&x| x == 0 || x.abs() > bf) {
                continue;
            }
            let bad = [a - b, 2 * a - b, a - 2 * b, a - 3 * b, 2 * a - 3 * b, a - 4 * b];
            if bad.iter().any(|&x| x % 6 == 0) {
                continue;
            }
            let mut v: Vec<i64> = w.iter().map(|x| x.abs()).collect();
            v.sort();
            let mut dup = false;
            for i in 1..6 {
                if v[i] == v[i - 1] {
                    dup = true;
                }
            }
            if dup {
                continue;
            }
            *fam.entry(v).or_insert(0) |= 4;
            cset += 1;
        }
    }
    let mut nsp = 0;
    for v in sporadic.iter() {
        if *v.last().unwrap() <= bf {
            *fam.entry(v.clone()).or_insert(0) |= 8;
            nsp += 1;
        }
    }
    let total = fam.len();
    let mut cnt = [0usize; 16];
    for (_, m) in fam.iter() {
        cnt[*m as usize] += 1;
    }
    println!("CLASSIFY bound {}: total distinct sets {} (UA-only {}, UB-only {}, UC-only {}, UA&UC {}, UB&UC {}, sporadic-only {}, other masks: {:?}); UC raw (A,B) pairs {} ; sporadic included {}", bf, total, cnt[1], cnt[2], cnt[4], cnt[5], cnt[6], cnt[8], cnt, cset, nsp);
    let ua = fam.values().filter(|&&m| m & 1 != 0).count();
    let ub = fam.values().filter(|&&m| m & 2 != 0).count();
    let uc = fam.values().filter(|&&m| m & 4 != 0).count();
    println!("  on UA {} on UB {} on UC {} none (sporadic) {}", ua, ub, uc, fam.values().filter(|&&m| m == 8).count());
    // verify each by exact ML test, and count by max element
    let mut bad = 0;
    for (v, _) in fam.iter() {
        if !ml_below(v, 6) {
            bad += 1;
            println!("  FAMILY MEMBER WITH ML >= 1/6 : {:?}", v);
        }
        if gcd_all(v) != 1 {
            println!("  NONPRIMITIVE {:?}", v);
        }
    }
    println!("  family members failing ML<1/6: {}", bad);
    for lim in [20, 34, 50, 60, 80, 110, 150, 200, 300] {
        if lim <= bf {
            println!("  family sets with max <= {}: {}", lim, fam.keys().filter(|v| *v.last().unwrap() <= lim).count());
        }
    }
    // brute force up to bb
    if bb > 0 {
        let mut times: Vec<(i64, i64)> = Vec::new();
        for q in 2..=41i64 {
            for a in 1..q {
                if gcd(a, q) == 1 {
                    times.push((a, q));
                }
            }
        }
        let nw = (times.len() + 63) / 64;
        let mut mask: Vec<Vec<u64>> = vec![vec![0u64; nw]; (bb + 1) as usize];
        for v in 1..=bb {
            for (ti, &(a, q)) in times.iter().enumerate() {
                let r = (v * a) % q;
                if 6 * r.min(q - r) >= q {
                    mask[v as usize][ti / 64] |= 1u64 << (ti % 64);
                }
            }
        }
        let mut surv: Vec<Vec<i64>> = Vec::new();
        let mut checked = 0u64;
        // DFS over increasing 6-subsets with running AND
        fn dfs(depth: usize, start: i64, bb: i64, cur: &mut Vec<i64>, accs: &mut Vec<Vec<u64>>, mask: &Vec<Vec<u64>>, nw: usize, surv: &mut Vec<Vec<i64>>, checked: &mut u64) {
            if depth == 6 {
                *checked += 1;
                if accs[6].iter().all(|&w| w == 0) {
                    surv.push(cur.clone());
                }
                return;
            }
            let need = 6 - depth as i64;
            let mut v = start;
            while v <= bb - need + 1 {
                for w in 0..nw {
                    accs[depth + 1][w] = accs[depth][w] & mask[v as usize][w];
                }
                cur.push(v);
                dfs(depth + 1, v + 1, bb, cur, accs, mask, nw, surv, checked);
                cur.pop();
                v += 1;
            }
        }
        let mut accs: Vec<Vec<u64>> = vec![vec![u64::MAX; nw]; 7];
        let mut cur = Vec::new();
        dfs(0, 1, bb, &mut cur, &mut accs, &mask, nw, &mut surv, &mut checked);
        let mut brute: HashSet<Vec<i64>> = HashSet::new();
        let mut nonprim = 0;
        for v in surv.iter() {
            if ml_below(v, 6) {
                if gcd_all(v) == 1 {
                    brute.insert(v.clone());
                } else {
                    nonprim += 1;
                }
            }
        }
        println!("BRUTE bound {}: 6-subsets checked {} ; grid survivors {} ; ML<1/6 primitive {} (non-primitive ML<1/6 {})", bb, checked, surv.len(), brute.len(), nonprim);
        let famb: HashSet<Vec<i64>> = fam.keys().filter(|v| *v.last().unwrap() <= bb).cloned().collect();
        let only_b: Vec<_> = brute.difference(&famb).collect();
        let only_f: Vec<_> = famb.difference(&brute).collect();
        println!("  brute \\ families: {:?} ; families \\ brute: {:?}", only_b, only_f);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 3 && args[1] == "leaf" {
        let r1: Vec<i64> = args[2].split(',').map(|x| x.parse().unwrap()).collect();
        let r2: Vec<i64> = args[3].split(',').map(|x| x.parse().unwrap()).collect();
        let n = r1.len();
        let mut b = [[0i64; MX]; MX];
        let d = [[0i64; MX]; MX];
        for j in 0..n {
            b[0][j] = r1[j];
            b[1][j] = r2[j];
        }
        let nd = finish_node(n, n - 2, b, d, 2, 1);
        let cfg = Cfg { n, starts: 4, maxballs: 10, ball_mode: 0, leafsamp: 0, leafbb: true, leaflp: 0 };
        let mut wf = [1f64; MX];
        for j in 0..n {
            wf[j] = (nd.wn[j] as f64 / nd.det as f64).sqrt();
        }
        println!("wf {:?}", &wf[..n]);
        let lst = leaf_bb(&nd, &wf, 10);
        println!("leaf_bb -> {:?}", lst.iter().map(|x| (x.0[0], x.0[1], x.1)).collect::<Vec<_>>());
        let balls = propose_balls(&nd, &cfg);
        println!("balls {}", balls.len());
        return;
    }
    if args.len() > 4 && args[1] == "flagcheck" {
        flagcheck(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
        return;
    }
    if args.len() > 3 && args[1] == "leafclass" {
        let vs: Vec<i64> = args[2].split(',').map(|x| x.parse().unwrap()).collect();
        leafclass(&vs, args[3].parse().unwrap());
        return;
    }
    if args.len() > 4 && args[1] == "kzcheck" {
        kzcheck(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
        return;
    }
    if args.len() > 2 && args[1] == "classify" {
        let bf: i64 = args[2].parse().unwrap();
        let bb: i64 = args.get(3).map(|x| x.parse().unwrap()).unwrap_or(0);
        classify(bf, bb);
        return;
    }
    if args.len() > 2 && args[1] == "test" {
        let vs: Vec<i64> = args[2].split(',').map(|x| x.parse().unwrap()).collect();
        let cfg = Cfg { n: vs.len(), starts: 4, maxballs: 10, ball_mode: 0, leafsamp: 0, leafbb: false, leaflp: 0 };
        test_chain(&vs, &cfg);
        return;
    }
    let n: usize = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(4);
    let threads: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(1);
    let starts: usize = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(4);
    let maxballs: usize = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(10);
    let ball_mode: usize = args.get(5).map(|s| s.parse().unwrap()).unwrap_or(0);
    let nodelimit: usize = args.get(6).map(|s| s.parse().unwrap()).unwrap_or(usize::MAX);
    let leafsamp: usize = std::env::var("YGB_LEAFSAMP").ok().map(|x| x.parse().unwrap()).unwrap_or(0);
    let leaflp: usize = std::env::var("YGB_LEAFLP").ok().map(|x| x.parse().unwrap()).unwrap_or(0);
    let cfg = Cfg { n, starts, maxballs, ball_mode, leafsamp, leafbb: std::env::var("YGB_LEAFBB").is_ok(), leaflp };
    let t0 = Instant::now();
    eprintln!("ygb_tree n={} threads={} starts={} maxballs={} ball_mode={}", n, threads, starts, maxballs, ball_mode);

    // ---- depth 1: orbit representatives of h1 ----
    // reps: nonneg descending vectors, primitive, >= 2 nonzero, |h|^2 < C_{n-1}/(4 rho^2), rho=(n-2)/(2n)
    // exact: N (n-2)^2 3^{n-1} < 3 (4^{n-1}-3^{n-1}) n^2
    let mut h1_all: Vec<V> = Vec::new();
    {
        let lhs_f = |nn: i128| nn * ((n - 2) * (n - 2)) as i128 * pow(3, n - 1);
        let rhs = 3 * (pow(4, n - 1) - pow(3, n - 1)) * (n * n) as i128;
        let maxe = 8i64;
        let mut cur = [0i64; MX];
        fn rec(i: usize, n: usize, maxv: i64, cur: &mut [i64; MX], out: &mut Vec<V>, lhs_f: &dyn Fn(i128) -> i128, rhs: i128) {
            if i == n {
                let nn: i128 = cur[..n].iter().map(|&x| (x * x) as i128).sum();
                if nn == 0 {
                    return;
                }
                if lhs_f(nn) >= rhs {
                    return;
                }
                let mut g = 0;
                for j in 0..n {
                    g = gcd(g, cur[j]);
                }
                if g != 1 {
                    return;
                }
                let nz = cur[..n].iter().filter(|&&x| x != 0).count();
                if nz < 2 {
                    return;
                }
                out.push(*cur);
                return;
            }
            for v in 0..=maxv {
                cur[i] = v;
                let part: i128 = cur[..=i].iter().map(|&x| (x * x) as i128).sum();
                if lhs_f(part) >= rhs {
                    break;
                }
                rec(i + 1, n, v, cur, out, lhs_f, rhs);
            }
            cur[i] = 0;
        }
        rec(0, n, maxe, &mut cur, &mut h1_all, &lhs_f, rhs);
    }
    // rec produced descending? it produced non-increasing sequences (cur[i] <= previous) - yes via maxv=v, but index order: first entry up to maxe
    println!("TABLE n={} h1 orbits (>=2 nonzero, bound): {}", n, h1_all.len());
    let root = root_node(n);
    let mut st0 = Stats::default();
    let mut depth2: Vec<Node> = Vec::new();
    let mut d2h: Vec<(V, V)> = Vec::new();
    let stride: usize = std::env::var("YGB_STRIDE").ok().map(|x| x.parse().unwrap()).unwrap_or(1);
    let mut d1_pass_s = 0u64;
    let mut d1_adm = 0u64;
    let mut orbit_cands_d2 = 0u64;
    let verify_orbits = std::env::var("YGB_VERIFY_ORBITS").is_ok();
    let ps_all = if verify_orbits { perms(n) } else { Vec::new() };
    let mut vmap: HashMap<Vec<(i64, i64)>, Vec<Vec<i64>>> = HashMap::new();
    let mut bmap: HashMap<Vec<Vec<i64>>, Vec<(i64, i64)>> = HashMap::new();
    let mut orbit_bad = 0u64;
    // top-tree export (YGB_TOP=path): per h1 fate, per depth-1 node data + child fates
    let topp = std::env::var("YGB_TOP").ok();
    let mut top_lines: Vec<String> = Vec::new();
    let mut top_children: Vec<(usize, [i64; MX], V, Option<Vec<(i64, i64)>>, V)> = Vec::new(); // (line idx, c, h2, key|None=NADM, h1v)
    let mut key_idx: HashMap<Vec<(i64, i64)>, usize> = HashMap::new();
    let vs = |v: &[i64]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
    for h in h1_all.iter() {
        let nn: i128 = h[..n].iter().map(|&x| (x * x) as i128).sum();
        let mut cc = [0i64; MX];
        cc[..n].copy_from_slice(&h[..n]);
        if !s_survives(&root, &root.balls[0], &cc, nn) {
            top_lines.push(format!("H1S {}", vs(&h[..n])));
            continue;
        }
        d1_pass_s += 1;
        let (mut ch, h1v) = make_child(&root, &cc);
        if !admissible(&ch) {
            let mut l = format!("H1NADM {} | B", vs(&h[..n]));
            for i in 0..ch.m { l.push_str(&format!(" {}", vs(&ch.b[i][..n]))); }
            top_lines.push(l);
            continue;
        }
        d1_adm += 1;
        ch.balls = propose_balls(&ch, &cfg);
        if ch.balls.is_empty() {
            if ch.m == 2 {
                st0.crit += 1;
            } else {
                st0.errors.push(format!("depth1 node without ball h1={:?}", &h[..n]));
            }
            top_lines.push(format!("H1ERR {}", vs(&h[..n])));
            continue;
        }
        st0.depth_nodes[1] += 1;
        st0.ball_total += ch.balls.len() as u64;
        // children of ch (depth 2), orbit reduce
        if ch.m == 2 {
            // n == 3, not used
            continue;
        }
        let rmax = ch.balls.iter().map(|b| b.r).max().unwrap();
        let rho = rmax as f64 / (1u64 << 30) as f64;
        let bd = cvals(n - 1 - 1) / (4.0 * rho * rho) * (1.0 + 1e-9);
        let bd = {
            // children of depth-1 node: C_{n-k-1} with k=1
            let _ = bd;
            cvals(n - 2) / (4.0 * rho * rho) * (1.0 + 1e-9)
        };
        let mut c = [0i64; MX];
        let mut z = [0f64; MX];
        let mut surv: Vec<[i64; MX]> = Vec::new();
        let kzmode0 = envu("YGB_KZ");
        let (mut d1shell, mut d1k) = (0u64, 0u64);
        {
            let mut f = |cc: &[i64; MX]| {
                let mut g = 0;
                for i in 0..ch.m {
                    g = gcd(g, cc[i]);
                }
                if g != 1 {
                    return;
                }
                let nn = quad_n(&ch, cc);
                if !r_ok(&ch, nn) {
                    return;
                }
                d1shell += 1;
                if (kzmode0 > 0 && envu("YGB_EXACT") == 0 && kz_level(&ch, cc) == 1) || (envu("YGB_EXACT") > 0 && envu("YGB_RP") > 0 && !rplus_ok(&ch, cc, nn)) {
                    d1k += 1;
                    return;
                }
                for b in ch.balls.iter() {
                    if !s_survives(&ch, b, cc, nn) {
                        return;
                    }
                }
                surv.push(*cc);
            };
            enum_rec(&ch.chol, ch.m, 0, bd, &mut c, &mut z, 0.0, true, &mut f);
        }
        eprintln!("depth1 node h1 {:?}: shell {} kz-killed {} surv {}", &h[..n], d1shell, d1k, surv.len());
        let line_idx = top_lines.len();
        if topp.is_some() {
            let m = ch.m;
            let (cn, cd) = c_num_den(n - 2);
            let bx: Vec<i64> = (0..m).map(|i| box_bound(&ch, i, rmax, cn, cd)).collect();
            for cc in surv.iter() {
                for i in 0..m { assert!(cc[i].abs() <= bx[i], "survivor outside box"); }
            }
            let mut l = format!("NODE {} | {} | B", vs(&h[..n]), m);
            for i in 0..m { l.push_str(&format!(" {}", vs(&ch.b[i][..n]))); }
            l.push_str(&format!(" | E {} | X", vs(&ch.e[..n])));
            for x in 0..n { for i in 0..m { l.push_str(&format!(" {}", ch.d[i][x])); } }
            l.push_str(&format!(" | D {} | ADJ", ch.det));
            for i in 0..m { for j in 0..m { l.push_str(&format!(" {}", ch.adj[i][j])); } }
            l.push_str(" | WN");
            for j in 0..n { l.push_str(&format!(" {}", ch.wn[j])); }
            l.push_str(&format!(" | BALLS {}", ch.balls.len()));
            for b in ch.balls.iter() { l.push_str(&format!(" {} {}", vs(&b.t[..m]), b.r)); }
            l.push_str(&format!(" | BOX {} | NCH {}", vs(&bx), surv.len()));
            top_lines.push(l);
        }
        let mut seen: HashSet<Vec<(i64, i64)>> = HashSet::new();
        for cc in surv.iter() {
            let (mut ch2, h2) = make_child(&ch, cc);
            if !admissible(&ch2) {
                top_children.push((line_idx, *cc, h2, None, h1v));
                continue;
            }
            orbit_cands_d2 += 1;
            let key = canon_l2(&h1v, &h2, n);
            top_children.push((line_idx, *cc, h2, Some(key.clone()), h1v));
            if verify_orbits {
                let bk = brute_canon_l2(&h1v, &h2, n, &ps_all);
                let e = vmap.entry(key.clone()).or_insert_with(|| bk.clone());
                if *e != bk {
                    println!("ORBIT MISMATCH: same key, different brute classes");
                    orbit_bad += 1;
                }
                let e2 = bmap.entry(bk.clone()).or_insert_with(|| key.clone());
                if *e2 != key {
                    println!("ORBIT MISMATCH: same brute class, different keys");
                    orbit_bad += 1;
                }
            }
            if !seen.insert(key) {
                continue;
            }
            ch2.balls = propose_balls(&ch2, &cfg);
            if ch2.balls.is_empty() {
                if ch2.m == 2 {
                    st0.crit += 1;
                    let mut rows = Vec::new();
                    for i in 0..2 {
                        rows.push(ch2.b[i][..n].to_vec());
                    }
                    st0.crit_forms.push(rows);
                } else {
                    st0.errors.push(format!("depth2 node without ball (n={})", n));
                }
                continue;
            }
            st0.depth_nodes[2] += 1;
            st0.ball_total += ch2.balls.len() as u64;
            st0.ball_hist[ch2.balls.len().min(11)] += 1;
            if ch2.m == 2 {
                st0.leaves_with_ball += 1;
            }
            key_idx.insert(canon_l2(&h1v, &h2, n), depth2.len());
            depth2.push(ch2);
            d2h.push((h1v, h2));
        }
    }
    eprintln!(
        "prep done {:.1}s: h1 passing S {} admissible {}, depth1 with ball {}, depth2 admissible-candidates(pre-orbit) {}, depth2 reps with ball {}",
        t0.elapsed().as_secs_f64(),
        d1_pass_s,
        d1_adm,
        st0.depth_nodes[1],
        orbit_cands_d2,
        depth2.len()
    );
    if let Some(tp) = topp.as_ref() {
        let ps = perms(n);
        let mut chl: Vec<Vec<String>> = vec![Vec::new(); top_lines.len()];
        let mut nerr = 0usize;
        for (li, c, h2, key, h1v) in top_children.iter() {
            let m = n - 1;
            let cs = vs(&c[..m]);
            match key {
                None => chl[*li].push(format!("CH {} NADM", cs)),
                Some(k) => match key_idx.get(k) {
                    None => { nerr += 1; chl[*li].push(format!("CH {} ERR", cs)); }
                    Some(&ri) => {
                        let (r1, r2) = d2h[ri];
                        let mut found = None;
                        'outer: for p in ps.iter() {
                            for mask in 0..(1u32 << n) {
                                let sg: Vec<i64> = (0..n).map(|i| if mask >> i & 1 == 1 { -1 } else { 1 }).collect();
                                if (0..n).any(|i| sg[i] * h1v[p[i]] != r1[i]) { continue; }
                                for s in [1i64, -1] {
                                    let i0 = (0..n).find(|&i| r1[i] != 0).unwrap();
                                    let num = sg[i0] * h2[p[i0]] - s * r2[i0];
                                    if num % r1[i0] != 0 { continue; }
                                    let a = num / r1[i0];
                                    if (0..n).all(|i| sg[i] * h2[p[i]] == s * r2[i] + a * r1[i]) {
                                        found = Some((p.clone(), sg.clone(), s, a));
                                        break 'outer;
                                    }
                                }
                            }
                        }
                        match found {
                            Some((p, sg, s, a)) => chl[*li].push(format!("CH {} H2 {} REP {} P {} S {} {} {}", cs, vs(&h2[..n]), ri, p.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), vs(&sg), s, a)),
                            None => { nerr += 1; chl[*li].push(format!("CH {} NOWIT", cs)); }
                        }
                    }
                },
            }
        }
        let mut out = format!("TOP v1 n={} h1={} reps={} errors={}\n", n, top_lines.len(), depth2.len(), nerr + st0.errors.len());
        for (i, l) in top_lines.iter().enumerate() {
            out.push_str(l); out.push('\n');
            for c in chl[i].iter() { out.push_str(c); out.push('\n'); }
        }
        std::fs::write(tp, out).unwrap();
        eprintln!("TOP written {} ({} h1, {} children, errors {})", tp, top_lines.len(), top_children.len(), nerr);
    }
    if verify_orbits {
        println!("ORBIT VERIFY: mismatches {} ; keys {} brute classes {}", orbit_bad, vmap.len(), bmap.len());
    }
    if envu("YGB_EXACT") > 0 {
        run_exact(n, threads, &cfg, &depth2, &d2h, t0);
        return;
    }
    let ntask = depth2.len().min(nodelimit);
    let total = Mutex::new(st0);
    // ---- phase 1 (parallel over depth-2 reps): survivors (children passing (R),(S)) ----
    let t1 = Instant::now();
    let surv_lists: Mutex<Vec<(usize, Vec<[i64; MX]>)>> = Mutex::new(Vec::new());
    {
        let next = AtomicUsize::new(0);
        std::thread::scope(|sc| {
            for _ in 0..threads {
                sc.spawn(|| {
                    let mut st = Stats::default();
                    let mut local: Vec<(usize, Vec<[i64; MX]>)> = Vec::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::SeqCst);
                        if i >= ntask {
                            break;
                        }
                        if depth2[i].m > 2 && i % stride == 0 {
                            let sv = survivors(&depth2[i], &mut st);
                            local.push((i, sv));
                        }
                    }
                    surv_lists.lock().unwrap().extend(local);
                    let mut g = total.lock().unwrap();
                    merge(&mut g, st);
                });
            }
        });
    }
    let mut surv_lists = surv_lists.into_inner().unwrap();
    surv_lists.sort_by_key(|x| x.0);
    let mut tasks: Vec<(usize, [i64; MX])> = Vec::new();
    for (i, sv) in surv_lists.iter() {
        for c in sv.iter() {
            tasks.push((*i, *c));
        }
    }
    drop(surv_lists);
    eprintln!("phase1 done {:.1}s ({:.1}s since start): {} depth-3 survivor tasks", t1.elapsed().as_secs_f64(), t0.elapsed().as_secs_f64(), tasks.len());
    // ---- phase 2 (parallel over (rep, child) tasks, plus leaf reps for n=4) ----
    let leaf_reps: Vec<usize> = (0..ntask).filter(|&i| depth2[i].m == 2).collect();
    let ntot = tasks.len() + leaf_reps.len();
    let next = AtomicUsize::new(0);
    let doneb = AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut st = Stats::default();
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    if i >= ntot {
                        break;
                    }
                    if i < tasks.len() {
                        let (r, c) = &tasks[i];
                        st.cur_rep = *r;
                        process_child(&depth2[*r], c, &cfg, &mut st);
                    } else {
                        expand(&depth2[leaf_reps[i - tasks.len()]], &cfg, &mut st);
                    }
                    let dn = doneb.fetch_add(1, Ordering::SeqCst) + 1;
                    if dn % 20000 == 0 {
                        eprintln!("progress {}/{} tasks, {:.1}s", dn, ntot, t0.elapsed().as_secs_f64());
                    }
                }
                let mut g = total.lock().unwrap();
                merge(&mut g, st);
            });
        }
    });
    let st = total.into_inner().unwrap();
    let el = t0.elapsed().as_secs_f64();
    println!("RESULT n={} tasks={}/{} starts={} maxballs={} ball_mode={} seconds={:.1} rss_mb={:.0}", n, ntask, depth2.len(), starts, maxballs, ball_mode, el, peak_rss_mb());
    println!("h1_orbits {}", h1_all.len());
    for d in 1..=n - 2 {
        println!("depth{}_nodes_with_ball {}", d, st.depth_nodes[d]);
    }
    println!("critical_leaves {}", st.crit);
    println!("candidates {}", st.cand);
    println!("candidates_by_rho_shrink {:?} (shrinks {:?})", st.cand_s, SHR);
    println!("lines_by_rho_shrink {:?}", st.lines_s);
    println!("lines {}", st.lines);
    println!("lines_nonzero_distinct {}", st.lines_nz_distinct);
    println!("lines_ML_below {} ; found_distinct_up_to_symmetry {}", st.found_lines_ml, st.found_set.len());
    let mut fl: Vec<&Vec<i64>> = st.found_set.iter().collect();
    fl.sort();
    for v in fl {
        println!("FOUND {:?}", v);
    }
    println!("balls_total {} ; ball_count_hist(nodes by #balls, depth>=2) {:?}", st.ball_total, st.ball_hist);
    println!("enum_vectors_per_parent_depth {:?}", &st.enum_cands[..n]);
    println!("passed_RS_per_parent_depth {:?}", &st.passed_rs[..n]);
    println!("time_ns_by_part [survivors, make_child, balls(m>2), balls(leaf), leaf_stage] = {:?}", st.tm);
    println!("leaf_stage_count {} sum_of_leaf_rmax {}", st.nleaf_stage, st.rsum);
    println!("errors {}", st.errors.len());
    println!("X {:?}", st.x);
    println!("PRUNE d3: U-killed {} KZ1-killed {} KZ2-killed {} ; leaf cands: U-killed {} KZ1-killed {} KZ2-killed {}", st.x[37], st.x[35], st.x[36], st.x[38], st.x[39], st.x[40]);
    println!("POLY cands with width<1 on the alive cell of the largest ball {} ; of these missing the cell {} ; leaves with degenerate cell {}", st.x[41], st.x[42], st.x[43]);
    println!("D3 enum {} failR {} killed_by_maxball {} killed_by_other {} surv {} nodes {} cyl_nodes {} enum_under_cyl {}", st.x[0], st.x[1], st.x[5], st.x[2], st.x[3], st.x[6], st.x[7], st.x[8]);
    println!("LEAF leaves {} zero_cand {} cyl_leaves {} leaves_under_cyl3 {}", st.x[9], st.x[10], st.x[11], st.x[17]);
    println!("CAND total {} in_cyl_leaves {} in_cyl_leaves_passP {} under_cyl3 {} nzdistinct {} nzd_P {} nzd_P_Q {}", st.x[12], st.x[13], st.x[14], st.x[18], st.x[15], st.x[16], st.x[19]);
    println!("CANDHIST leaves by #cand [0,1-10,11-100,101-1000,>1000] {:?} cand sums {:?}", &st.x[20..25], &st.x[25..30]);
    println!("LINES total {} nzd_P {} nzd_P_Q {}", st.x[30], st.x[31], st.x[32]);
    {
        // stabilizers of the chain (h1, L2) among signed permutations, for sampled reps
        let ps = perms(n);
        let mut tot = [0f64; 6];
        let mut red = [0f64; 6];
        let mut red2 = [0f64; 6];
        let mut cylm = [0f64; 6];
        let mut critm = [0f64; 6];
        let mut stab_hist: HashMap<u64, (u64, u64)> = HashMap::new();
        let mut masses: Vec<[u64; 6]> = Vec::new();
        let mut info: Vec<(u64, usize, u64, bool, [u64; 6])> = Vec::new();
        println!("D3 empty_shell_nodes {} zero_surv_nodes {}", st.x[33], st.x[34]);
        let mut tl = st.top_leaves.clone();
        tl.sort_by(|a, b| b.0.cmp(&a.0));
        for t in tl.iter().take(25) {
            println!("TOPLEAF cand {} lines {} rep {} basis {:?}", t.0, t.1, t.3, t.2);
        }
        for (r, mass) in st.rep_mass.iter() {
            let (h1, h2) = &d2h[*r];
            let nd = &depth2[*r];
            let mut cnt = 0u64;
            for p in ps.iter() {
                for sg in 0..(1usize << n) {
                    let mut ok = true;
                    let mut plus = true;
                    let mut minus = true;
                    for j in 0..n {
                        let g = (if (sg >> j) & 1 == 1 { -1 } else { 1 }) * h1[p[j]];
                        if g != h1[j] { plus = false; }
                        if g != -h1[j] { minus = false; }
                        if !plus && !minus { ok = false; break; }
                    }
                    if !ok { continue; }
                    // g h2 orthogonal to all rows of Lambda2
                    for i in 0..nd.m {
                        let mut s = 0i64;
                        for j in 0..n {
                            s += (if (sg >> j) & 1 == 1 { -1 } else { 1 }) * h2[p[j]] * nd.b[i][j];
                        }
                        if s != 0 { ok = false; break; }
                    }
                    if ok { cnt += 1; }
                }
            }
            let eff = (cnt / 2) as f64;
            let jn = free_coords(nd).len();
            let upart = [1f64, 2.0, 8.0, 48.0, 384.0][jn.min(4)];
            let resid = (eff / upart).max(1.0);
            for i in 0..6 {
                red2[i] += mass[i] as f64 / resid;
            }
            let cyl = is_cyl(nd).is_some();
            let e = stab_hist.entry(cnt / 2).or_insert((0, 0));
            e.0 += 1;
            e.1 += mass[1];
            for i in 0..6 {
                tot[i] += mass[i] as f64;
                red[i] += mass[i] as f64 / eff;
                if cyl { cylm[i] += mass[i] as f64; }
                if mass[3] > 0 { critm[i] += mass[i] as f64; }
            }
            masses.push(*mass);
            info.push((mass[2], *r, cnt / 2, cyl, *mass));
        }
        println!("REPMASS [d3enum, leaves, cands, crit, lines, -] total {:?}", tot);
        println!("REPMASS after full chain-stabilizer division {:?}", red);
        println!("REPMASS after dividing by the residual |Stab|/|U-part| only {:?}", red2);
        println!("D2 (parent depth 2) enum {} failR {} KZ1 {} balls {}", st.x[44], st.x[45], st.x[46], st.x[47]);
        println!("REPMASS under cylinder depth-2 reps {:?}", cylm);
        println!("REPMASS under reps with a critical leaf in subtree {:?}", critm);
        info.sort_by(|a, b| b.0.cmp(&a.0));
        for t in info.iter().take(30) {
            println!("TOPREP rep {} h1 {:?} h2 {:?} stab {} cyl {} [d3enum,leaves,cands,crit,lines,d3shell] {:?}", t.1, &d2h[t.1].0[..n], &d2h[t.1].1[..n], t.2, t.3, t.4);
        }
        let mut sh: Vec<_> = stab_hist.iter().collect();
        sh.sort();
        println!("STABHIST (|Stab|/2 -> (reps, leaves)) {:?}", sh);
        for idx in [0usize, 1, 2] {
            let mut v: Vec<u64> = masses.iter().map(|m| m[idx]).collect();
            v.sort_by(|a, b| b.cmp(a));
            let t: u64 = v.iter().sum();
            let k1 = (v.len() + 99) / 100;
            let k10 = (v.len() + 9) / 10;
            let s1: u64 = v[..k1].iter().sum();
            let s10: u64 = v[..k10].iter().sum();
            println!("CONC idx {} reps {} total {} top1% {} top10% {} max {}", idx, v.len(), t, s1, s10, v[0]);
        }
    }
    for e in st.errors.iter().take(5) {
        println!("ERR {}", e);
    }
    // critical leaf classification
    if !st.crit_forms.is_empty() {
        let ps = perms(n);
        let mut classes: HashMap<Vec<Vec<i64>>, u64> = HashMap::new();
        // dedupe identical raw forms first for speed
        let mut raw: HashMap<Vec<Vec<i64>>, u64> = HashMap::new();
        for f in st.crit_forms.iter() {
            *raw.entry(hnf(f.clone(), n)).or_insert(0) += 1;
        }
        for (f, cnt) in raw.iter() {
            let cf = canon_lattice(f, n, &ps);
            *classes.entry(cf).or_insert(0) += cnt;
        }
        println!("critical leaf classes up to signed permutation: {}", classes.len());
        let mut cl: Vec<_> = classes.iter().collect();
        cl.sort();
        for (f, cnt) in cl {
            println!("CRIT class x{}: {:?}", cnt, f);
        }
        // targets
        let mut targets: Vec<(&str, Vec<Vec<i64>>)> = Vec::new();
        if n == 6 {
            targets.push(("UA", vec![vec![1, 2, 3, 4, 5, 0], vec![0, 0, 0, 0, 0, 1]]));
            targets.push(("UB", vec![vec![1, 3, 4, 5, 9, 0], vec![0, 0, 0, 0, 0, 1]]));
            targets.push(("UC", vec![vec![1, 0, 1, 2, 3, 3], vec![0, 1, 1, 1, 1, 2]]));
        }
        if n == 5 {
            targets.push(("T(1,2,3,4)xT", vec![vec![1, 2, 3, 4, 0], vec![0, 0, 0, 0, 1]]));
            targets.push(("T(1,3,4,7)xT", vec![vec![1, 3, 4, 7, 0], vec![0, 0, 0, 0, 1]]));
        }
        for (name, rows) in targets {
            let cf = canon_lattice(&hnf(rows, n), n, &ps);
            println!("TARGET {} present={} canonical={:?}", name, classes.contains_key(&cf), cf);
        }
    }
}

// =====================================================================================================
// EXACT RULES (ygb_exact, 2026-12-10): R+ in integer form, S+ point test in parent coordinates,
// exact leaf polygons (rational vertices, denominator QP), shell line statistics, certificate output.
// =====================================================================================================



fn egcd(a: i64, b: i64) -> (i64, i64, i64) {
    if b == 0 {
        if a < 0 { (-a, -1, 0) } else { (a, 1, 0) }
    } else {
        let (g, x, y) = egcd(b, a.rem_euclid(b));
        // g = x b + y (a mod b) = x b + y (a - q b) = y a + (x - q y) b
        let q = a.div_euclid(b);
        (g, y, x - q * y)
    }
}

// y with y . c = 1 (c primitive, m entries)
fn bezout_vec(c: &[i64; MX], m: usize) -> [i64; MX] {
    let mut y = [0i64; MX];
    let mut g = 0i64;
    for i in 0..m {
        if c[i] == 0 { continue; }
        if g == 0 {
            g = c[i];
            y[i] = 1;
            continue;
        }
        let (g2, s, t) = egcd(g, c[i]);
        for x in 0..m { y[x] *= s; }
        y[i] += t;
        g = g2;
    }
    assert!(g == 1 || g == -1, "bezout: c not primitive");
    if g == -1 { for x in 0..m { y[x] = -y[x]; } }
    let s: i64 = (0..m).map(|i| y[i] * c[i]).sum();
    assert!(s == 1);
    y
}

fn set_ab(nd: &mut Node) {
    let mut beta = [0i128; MX];
    for i in 0..nd.m {
        let mut s = 0i128;
        for x in 0..nd.n { s += nd.b[i][x] as i128 * nd.e[x] as i128; }
        beta[i] = s;
    }
    for i in 0..nd.m {
        let mut s = 0i128;
        for j in 0..nd.m { s += nd.adj[i][j] * beta[j]; }
        nd.ab[i] = s;
    }
}

// (R+) exact: keep iff N D^- + a^2 >= D^2, a = dist(c . adj beta, D Z). Depth 0: no condition.
fn rplus_ok(p: &Node, c: &[i64; MX], nn: i128) -> bool {
    if p.k == 0 { return true; }
    let mut a = 0i128;
    for i in 0..p.m { a += c[i] as i128 * p.ab[i]; }
    let r = a.rem_euclid(p.det);
    let a = r.min(p.det - r);
    nn * p.dpar + a * a >= p.det * p.det
}

fn c_num_den(t: usize) -> (i128, i128) {
    // C_t = 3 (4^t - 3^t) / 3^t
    (3 * (pow(4, t) - pow(3, t)), pow(3, t))
}

// S+ test in parent coordinates: child class c of node p (depth k), point x = tau B / 2^40 with c . tau = 0 mod 2^40.
// returns true if the child is dead on arrival.  t = n-k-2.  Overflow -> false (conservative).
fn splus_dead(p: &Node, c: &[i64; MX], tau: &[i64; MX]) -> bool {
    let n = p.n;
    let m = p.m;
    let t = n - p.k - 2;
    let (cn, cd) = c_num_den(t); // C = cn/cd
    let nn = quad_n(p, c);
    let q = P40;
    let mut ct = 0i128;
    for i in 0..m { ct += c[i] as i128 * tau[i] as i128; }
    if ct.rem_euclid(q) != 0 { return false; }
    // adj c
    let mut ac = [0i128; MX];
    for i in 0..m { for j in 0..m { ac[i] += p.adj[i][j] * c[j] as i128; } }
    for j in 0..n {
        let mut qj = 0i128;
        let mut xj = 0i128;
        for i in 0..m {
            qj += p.b[i][j] as i128 * ac[i];
            xj += tau[i] as i128 * p.b[i][j] as i128;
        }
        let dj = dist40(xj);
        let nd_q = n as i128 * dj - q;
        if nd_q < 0 { return false; }
        let w = match p.wn[j].checked_mul(nn) { Some(v) => v - qj * qj, None => return false };
        if w < 0 { panic!("negative child weight"); }
        // N^2 (n d - Q)^2 cd >= cn n^2 Q^2 w   [C = cn/cd ; inequality 3 N^2 (nd-Q)^2 >= 3 C n^2 Q^2 w / 3]
        let lhs = nn.checked_mul(nd_q).and_then(|x| x.checked_mul(x)).and_then(|x| x.checked_mul(cd)).and_then(|x| x.checked_mul(3));
        let rhs = (cn * (n * n) as i128).checked_mul(q).and_then(|x| x.checked_mul(q)).and_then(|x| x.checked_mul(w));
        match (lhs, rhs) {
            (Some(l), Some(r)) => { if l < r { return false; } }
            _ => return false,
        }
    }
    true
}

// tau (parent coords, units 2^-40) of the child's ball centre t' (child coords): tau_i = sum_l t'_l (b'_l . d_i)
fn tau_of(p: &Node, ch: &Node, tc: &[i64; MX]) -> [i64; MX] {
    let mut tau = [0i64; MX];
    for i in 0..p.m {
        let mut s = 0i128;
        for l in 0..ch.m {
            let mut ml = 0i128;
            for x in 0..p.n { ml += ch.b[l][x] as i128 * p.d[i][x] as i128; }
            s += tc[l] as i128 * ml;
        }
        tau[i] = s.rem_euclid(P40) as i64;
    }
    tau
}

// M with b'_l = sum_i M_li b_i
fn mat_of(p: &Node, ch: &Node) -> Vec<Vec<i64>> {
    let mut mm = vec![vec![0i64; p.m]; ch.m];
    for l in 0..ch.m {
        for i in 0..p.m {
            let mut s = 0i64;
            for x in 0..p.n { s += ch.b[l][x] * p.d[i][x]; }
            mm[l][i] = s;
        }
        for x in 0..p.n {
            let s: i64 = (0..p.m).map(|i| mm[l][i] * p.b[i][x]).sum();
            assert!(s == ch.b[l][x], "mat_of");
        }
    }
    mm
}

#[derive(Clone)]
struct Poly {
    pts: Vec<[i128; 2]>, // vertices * q
    kap: [i64; MX],
    q: i128,
}

// exact alive cell containing the ball centre t (units 2^-40) of leaf nd: all pairwise intersections of the 2n
// boundary lines beta_j . s = kappa_j + 1/n, kappa_j + 1 - 1/n that satisfy every constraint; common denominator QD.
fn exact_poly(nd: &Node, t: &[i64; MX]) -> Option<Poly> {
    let n = nd.n;
    let mut kap = [0i64; MX];
    for j in 0..n {
        let x = t[0] as i128 * nd.b[0][j] as i128 + t[1] as i128 * nd.b[1][j] as i128;
        kap[j] = (n as i128 * x - P40).div_euclid(n as i128 * P40) as i64;
    }
    // lines: a . s = r / n  with r = n kappa + 1 or n kappa + n - 1
    let mut ls: Vec<([i128; 2], i128)> = Vec::new();
    for j in 0..n {
        let a = [nd.b[0][j] as i128, nd.b[1][j] as i128];
        let k = kap[j] as i128;
        let nn = n as i128;
        ls.push((a, nn * k + 1));
        ls.push((a, nn * k + nn - 1));
    }
    let mut verts: Vec<(i128, i128, i128)> = Vec::new(); // (X, Y, den) den > 0
    for u in 0..ls.len() {
        for v in u + 1..ls.len() {
            let (a, r) = ls[u];
            let (b, q) = ls[v];
            let det = a[0] * b[1] - a[1] * b[0];
            if det == 0 { continue; }
            // s = (r b1 - q a1, q a0 - r b0) / (n det)
            let mut x = r * b[1] - q * a[1];
            let mut y = q * a[0] - r * b[0];
            let mut den = n as i128 * det;
            if den < 0 { x = -x; y = -y; den = -den; }
            let g = gcd(gcd(x as i64, y as i64), den as i64) as i128;
            let (x, y, den) = (x / g, y / g, den / g);
            let ok = (0..n).all(|j| {
                let sv = nd.b[0][j] as i128 * x + nd.b[1][j] as i128 * y; // beta.s * den
                let k = kap[j] as i128;
                let nn = n as i128;
                nn * sv >= den * (nn * k + 1) && nn * sv <= den * (nn * k + nn - 1)
            });
            if ok && !verts.contains(&(x, y, den)) { verts.push((x, y, den)); }
        }
    }
    if verts.len() < 3 { return None; }
    let mut l: i128 = 1;
    for v in verts.iter() { l = l / gcd(l as i64, v.2 as i64) as i128 * v.2; }
    if l > (1i128 << 40) { return None; }
    let pts: Vec<[i128; 2]> = verts.iter().map(|v| [v.0 * (l / v.2), v.1 * (l / v.2)]).collect();
    let pl = Poly { pts, kap, q: l };
    assert!(pl.pts.iter().all(|p| poly_pt_ok(nd, &pl, p)));
    Some(pl)
}

fn poly_pt_ok(nd: &Node, pl: &Poly, p: &[i128; 2]) -> bool {
    let kap = &pl.kap;
    let qp = pl.q;
    let n = nd.n as i128;
    for j in 0..nd.n {
        let s = nd.b[0][j] as i128 * p[0] + nd.b[1][j] as i128 * p[1];
        let k = kap[j] as i128;
        if n * s < qp * (n * k + 1) || n * s > qp * (n * k + n - 1) { return false; }
    }
    true
}

// polygon kill: some integer in [min c.p, max c.p]
fn poly_kills(pl: &Poly, c: &[i64; MX]) -> bool {
    let qp = pl.q;
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for p in pl.pts.iter() {
        let v = c[0] as i128 * p[0] + c[1] as i128 * p[1];
        lo = lo.min(v);
        hi = hi.max(v);
    }
    let z = -((-lo).div_euclid(qp)); // ceil(lo/qp)
    z * qp <= hi
}

// parallelogram bounds from the vertex-difference pair with largest |det|: |c_1| <= e1, |c_2| <= e2
fn poly_box(pl: &Poly) -> (i64, i64, [i128; 2], [i128; 2]) {
    let qp = pl.q;
    let k = pl.pts.len();
    let mut best = (0i128, [0i128; 2], [0i128; 2]);
    let mut difs: Vec<[i128; 2]> = Vec::new();
    let mut idx: Vec<(usize, usize)> = Vec::new();
    for a in 0..k { for b in a + 1..k { difs.push([pl.pts[a][0] - pl.pts[b][0], pl.pts[a][1] - pl.pts[b][1]]); idx.push((a, b)); } }
    let mut bi = (0usize, 0usize, 0usize, 0usize);
    for a in 0..difs.len() {
        for b in a + 1..difs.len() {
            let d = (difs[a][0] * difs[b][1] - difs[a][1] * difs[b][0]).abs();
            if d > best.0 { best = (d, difs[a], difs[b]); bi = (idx[a].0, idx[a].1, idx[b].0, idx[b].1); }
        }
    }
    LASTPP.with(|x| *x.borrow_mut() = bi);
    let (dt, d1, d2) = best;
    if dt == 0 { return (i64::MAX, i64::MAX, d1, d2); }
    // |c . d1| < qp, |c . d2| < qp  =>  |c_1| dt < qp (|d1_y| + |d2_y|), |c_2| dt < qp (|d1_x| + |d2_x|)
    // so |c_1| <= e1 with (e1+1) dt >= qp(|d1y|+|d2y|)
    let e1 = ((qp * (d1[1].abs() + d2[1].abs()) - 1) / dt) as i64;
    let e2 = ((qp * (d1[0].abs() + d2[0].abs()) - 1) / dt) as i64;
    (e1, e2, d1, d2)
}

// box bound for children of node p: |c_i| <= B_i, B_i = max with B_i^2 <= bound * Gamma_ii, bound = C/(4 rho^2)
// exact: B_i^2 * 4 r^2 cd <= cn Gamma_ii 2^60  (r in 2^-30 units)
fn gram_ii(p: &Node, i: usize) -> i128 {
    (0..p.n).map(|x| (p.b[i][x] as i128) * (p.b[i][x] as i128)).sum()
}
fn box_bound(p: &Node, i: usize, r: i128, cn: i128, cd: i128) -> i64 {
    let g = gram_ii(p, i);
    let rhs = cn * g * (1i128 << 60);
    let den = 4 * r * r * cd;
    let mut b = isqrt(rhs / den);
    while (b + 1) * (b + 1) * den <= rhs { b += 1; }
    while b * b * den > rhs { b -= 1; }
    b as i64
}

// witness time a/q for |v| (all ||v_j a/q|| >= 1/n), searched like ml_below
fn witness(vabs: &[i64], n: usize) -> Option<(i64, i64)> {
    let nn = n as i64;
    for q in 2..=60i64 {
        for a in 1..q {
            if vabs.iter().all(|&v| { let r = (v * a) % q; nn * r.min(q - r) >= q }) { return Some((a, q)); }
        }
    }
    for i in 0..vabs.len() {
        for j in i..vabs.len() {
            let l = vabs[i] + vabs[j];
            for mm in 1..l {
                if vabs.iter().all(|&v| { let r = ((v as i128 * mm as i128) % l as i128) as i64; nn * r.min(l - r) >= l }) { return Some((mm, l)); }
            }
        }
    }
    None
}

// ---------------- exact tree driver (per depth-2 representative) ----------------
#[derive(Default, Clone)]
struct XS {
    // interior nodes (rank >= 3), children enumeration
    enum_in_ell: u64, interior: u64, shell: u64, k_rplus: u64, k_u: u64, k_s: u64, surv: u64, lines_shell: u64,
    box_pts: u64, nodes_enum: u64, nodes_empty_shell: u64,
    // children
    nadm: u64, crit: u64, dead_splus: u64, dead_try_fail_zero_cand: u64, nodes_d3: u64, leaves: u64,
    // leaves
    leaf_cands: u64, leaf_k_rplus: u64, leaf_k_u: u64, leaf_cands_after: u64, leaf_poly_kill: u64, leaf_poly_fail: u64,
    leaf_lines: u64, leaf_lines_s: u64, leaf_wit: u64, leaf_z: u64, leaf_found: u64, leaf_pbox_pts: u64, leaf_ellbox_pts: u64,
    leaf_with_cands: u64, xchk_bad: u64, wcheck_bad: u64, leaf_width1: u64, leaf_par_pts: u64, leaf_polar_pts: u64,
    found: HashSet<Vec<i64>>, crit_forms: Vec<Vec<Vec<i64>>>,
}

fn xs_merge(a: &mut XS, b: XS) {
    macro_rules! add { ($($f:ident),*) => { $( a.$f += b.$f; )* } }
    add!(enum_in_ell, interior, shell, k_rplus, k_u, k_s, surv, lines_shell, box_pts, nodes_enum, nodes_empty_shell,
         nadm, crit, dead_splus, dead_try_fail_zero_cand, nodes_d3, leaves, leaf_cands, leaf_k_rplus, leaf_k_u, leaf_cands_after,
         leaf_poly_kill, leaf_poly_fail, leaf_lines, leaf_lines_s, leaf_wit, leaf_z, leaf_found, leaf_pbox_pts, leaf_ellbox_pts,
         leaf_with_cands, xchk_bad, wcheck_bad, leaf_width1, leaf_par_pts, leaf_polar_pts);
    a.found.extend(b.found);
    a.crit_forms.extend(b.crit_forms);
}

fn vfmt(v: &[i64]) -> String { v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",") }
fn mfmt(m: &Vec<Vec<i64>>) -> String { m.iter().map(|r| vfmt(r)).collect::<Vec<_>>().join(";") }

fn rmax_of(nd: &Node) -> i128 { nd.balls.iter().map(|b| b.r).max().unwrap() }

// in-ellipsoid test for children of p: 4 r^2 N cd < cn D 2^60, C = C_{n-k-1}
fn in_ell(p: &Node, r: i128, nn: i128) -> bool {
    let (cn, cd) = c_num_den(p.n - p.k - 1);
    4 * r * r * nn * cd < cn * p.det * (1i128 << 60)
}

fn jdata(nd: &Node) -> Vec<(usize, Vec<i64>)> {
    // free coordinates j with e_j = sum_i y_i b_i, y_i = d_i[j]
    free_coords(nd).iter().map(|&j| (j, (0..nd.m).map(|i| nd.d[i][j]).collect())).collect()
}

fn survivors_x(nd: &Node, xs: &mut XS, use_u: bool, use_rp: bool) -> Vec<[i64; MX]> {
    let n = nd.n;
    let rmax = rmax_of(nd);
    let rho = rmax as f64 / (1u64 << 30) as f64;
    let (cn, cd) = c_num_den(n - nd.k - 1);
    let bd = (cn as f64 / cd as f64) / (4.0 * rho * rho) * (1.0 + 1e-6);
    let jset = if use_u && nd.k >= 2 { free_coords(nd) } else { Vec::new() };
    let mut imax = 0;
    for (i, b) in nd.balls.iter().enumerate() { if b.r > nd.balls[imax].r { imax = i; } }
    let mut surv = Vec::new();
    let mut last: [i64; MX] = [i64::MIN; MX];
    let mut c = [0i64; MX];
    let mut z = [0f64; MX];
    let mut shell_here = 0u64;
    {
        let mut f = |cc: &[i64; MX]| {
            let mut g = 0;
            for i in 0..nd.m { g = gcd(g, cc[i]); }
            if g != 1 { return; }
            let nn = quad_n(nd, cc);
            if !in_ell(nd, rmax, nn) { return; }
            xs.enum_in_ell += 1;
            if !r_ok(nd, nn) { xs.interior += 1; return; }
            xs.shell += 1;
            shell_here += 1;
            if cc[..nd.m - 1] != last[..nd.m - 1] { xs.lines_shell += 1; last = *cc; }
            if use_rp && !rplus_ok(nd, cc, nn) {
                xs.k_rplus += 1;
                if std::env::var("YGB_XCHK").is_ok() && kz_level(nd, cc) != 1 { xs.xchk_bad += 1; }
                return;
            }
            if std::env::var("YGB_XCHK").is_ok() && kz_level(nd, cc) == 1 { xs.xchk_bad += 1; }
            if use_u && !u_keep(nd, cc, &jset) { xs.k_u += 1; return; }
            if !s_survives(nd, &nd.balls[imax], cc, nn) { xs.k_s += 1; return; }
            for b in nd.balls.iter() { if !s_survives(nd, b, cc, nn) { xs.k_s += 1; return; } }
            surv.push(*cc);
        };
        enum_rec(&nd.chol, nd.m, 0, bd, &mut c, &mut z, 0.0, true, &mut f);
    }
    xs.nodes_enum += 1;
    if shell_here == 0 { xs.nodes_empty_shell += 1; }
    let mut bx = 1u64;
    for i in 0..nd.m { bx *= 2 * box_bound(nd, i, rmax, cn, cd) as u64 + 1; }
    xs.box_pts += (bx + 1) / 2;
    xs.surv += surv.len() as u64;
    surv.sort();
    surv
}

fn leaf_x(nd: &Node, xs: &mut XS, use_u: bool, use_rp: bool, out: &mut Option<String>) {
    let n = nd.n;
    let mut ib = 0;
    for (i, b) in nd.balls.iter().enumerate() { if b.r > nd.balls[ib].r { ib = i; } }
    let ball = nd.balls[ib].clone();
    let rmax = ball.r;
    let rho = rmax as f64 / (1u64 << 30) as f64;
    let bd = 1.0 / (4.0 * rho * rho) * (1.0 + 1e-6);
    let jset = if use_u { free_coords(nd) } else { Vec::new() };
    let poly = exact_poly(nd, &ball.t);
    let mut c = [0i64; MX];
    let mut z = [0f64; MX];
    let mut lines: Vec<([i64; MX], String)> = Vec::new();
    let mut ncand = 0u64;
    {
        let mut f = |cc: &[i64; MX]| {
            if gcd(cc[0], cc[1]) != 1 { return; }
            let nn = quad_n(nd, cc);
            if !in_ell(nd, rmax, nn) { return; }
            if !r_ok(nd, nn) { return; }
            xs.leaf_cands += 1;
            if use_rp && !rplus_ok(nd, cc, nn) { xs.leaf_k_rplus += 1; return; }
            if use_u && !u_keep(nd, cc, &jset) { xs.leaf_k_u += 1; return; }
            xs.leaf_cands_after += 1;
            ncand += 1;
            let mut is_line_s = true;
            for b in nd.balls.iter() { if !s_survives(nd, b, cc, nn) { is_line_s = false; break; } }
            if is_line_s { xs.leaf_lines_s += 1; }
            if let Some(pl) = &poly {
                let vals: Vec<i128> = pl.pts.iter().map(|p| cc[0] as i128 * p[0] + cc[1] as i128 * p[1]).collect();
                if vals.iter().max().unwrap() - vals.iter().min().unwrap() < pl.q { xs.leaf_width1 += 1; }
                if poly_kills(pl, cc) { xs.leaf_poly_kill += 1; return; }
            }
            xs.leaf_lines += 1;
            let mut v = [0i64; MX];
            for x in 0..n { v[x] = -cc[1] * nd.b[0][x] + cc[0] * nd.b[1][x]; }
            let mut av: Vec<i64> = v[..n].iter().map(|x| x.abs()).collect();
            av.sort();
            let nzd = av[0] != 0 && (1..n).all(|i| av[i] != av[i - 1]);
            let res = if !nzd { xs.leaf_z += 1; "Z".to_string() } else {
                match witness(&av, n) {
                    Some((a, q)) => { xs.leaf_wit += 1; format!("W {} {}", a, q) }
                    None => { xs.leaf_found += 1; xs.found.insert(av.clone()); "F".to_string() }
                }
            };
            if res == "F" && !ml_below(&av, n) { xs.wcheck_bad += 1; }
            lines.push((*cc, res));
        };
        enum_rec(&nd.chol, 2, 0, bd, &mut c, &mut z, 0.0, true, &mut f);
    }
    if poly.is_none() && ncand > 0 { xs.leaf_poly_fail += 1; }
    if ncand > 0 { xs.leaf_with_cands += 1; }
    // Lean enumeration box: min(parallelogram box, ellipse box)
    let e1e = box_bound(nd, 0, rmax, 3, 3);
    let e2e = box_bound(nd, 1, rmax, 3, 3);
    let (mut e1, mut e2) = (e1e, e2e);
    if let Some(pl) = &poly {
        let (p1, p2, d1, d2) = poly_box(pl);
        e1 = e1.min(p1);
        e2 = e2.min(p2);
        let mut cnt = 0u64;
        for a in -e1..=e1 { for b in -e2..=e2 {
            if a < 0 || (a == 0 && b <= 0) { continue; }
            let s1 = a as i128 * d1[0] + b as i128 * d1[1];
            let s2 = a as i128 * d2[0] + b as i128 * d2[1];
            if s1.abs() < pl.q && s2.abs() < pl.q {
                cnt += 1;
                let vals: Vec<i128> = pl.pts.iter().map(|p| a as i128 * p[0] + b as i128 * p[1]).collect();
                let mut cc = [0i64; MX]; cc[0] = a; cc[1] = b;
                if vals.iter().max().unwrap() - vals.iter().min().unwrap() < pl.q && in_ell(nd, rmax, quad_n(nd, &cc)) { xs.leaf_polar_pts += 1; }
            }
        } }
        xs.leaf_par_pts += cnt;
    }
    xs.leaf_pbox_pts += (((2 * e1 + 1) * (2 * e2 + 1) + 1) / 2) as u64;
    xs.leaf_ellbox_pts += (((2 * e1e + 1) * (2 * e2e + 1) + 1) / 2) as u64;
    if let Some(o) = out.as_mut() {
        let jd = jdata(nd);
        o.push_str(&format!(" J {} BALL {},{},{}", jd.iter().map(|(j, y)| format!("{}:{}", j, vfmt(y))).collect::<Vec<_>>().join(" "), ball.t[0], ball.t[1], ball.r));
        match &poly {
            Some(pl) => {
                o.push_str(&format!(" KAP {} Q {} POLY {}", vfmt(&pl.kap[..n]), pl.q, pl.pts.iter().map(|p| format!("{},{}", p[0], p[1])).collect::<Vec<_>>().join(" ")));
            }
            None => o.push_str(" KAP - POLY -"),
        }
        let pp = LASTPP.with(|x| *x.borrow());
        o.push_str(&format!(" PBOX {} {} PP {},{},{},{}\n", e1, e2, pp.0, pp.1, pp.2, pp.3));
        lines.sort();
        for (cc, r) in lines.iter() { o.push_str(&format!("L {} {} {}\n", cc[0], cc[1], r)); }
    }
}

// process child class c of node p; returns cert text for this child (if out is Some)
fn child_x(p: &Node, cc: &[i64; MX], cfg: &Cfg, xs: &mut XS, use_u: bool, use_rp: bool, out: &mut Option<String>, use_splus: bool) {
    let n = p.n;
    let (mut ch, _h) = make_child(p, cc);
    let mm = mat_of(p, &ch);
    let pre = if p.k >= 3 { "D" } else { "C" };
    if let Some(o) = out.as_mut() { o.push_str(&format!("{} {} ", pre, vfmt(&cc[..p.m]))); }
    if !admissible(&ch) {
        xs.nadm += 1;
        if let Some(o) = out.as_mut() { o.push_str(&format!("NADM M {}\n", mfmt(&mm))); }
        return;
    }
    ch.balls = propose_balls(&ch, cfg);
    if ch.balls.is_empty() {
        if ch.m == 2 {
            xs.crit += 1;
            let rows: Vec<Vec<i64>> = (0..2).map(|i| ch.b[i][..n].to_vec()).collect();
            xs.crit_forms.push(rows);
            if let Some(o) = out.as_mut() { o.push_str(&format!("CRIT M {}\n", mfmt(&mm))); }
        } else {
            panic!("interior node without ball");
        }
        return;
    }
    // weight identity check: wn'_j D = wn_j N - q_j^2
    {
        let nn = quad_n(p, cc);
        assert!(ch.det == nn, "D' != N");
        let mut ac = [0i128; MX];
        for i in 0..p.m { for j in 0..p.m { ac[i] += p.adj[i][j] * cc[j] as i128; } }
        for j in 0..n {
            let qj: i128 = (0..p.m).map(|i| p.b[i][j] as i128 * ac[i]).sum();
            assert!(ch.wn[j] * p.det == p.wn[j] * nn - qj * qj, "weight identity");
        }
    }
    if ch.m == 2 { xs.leaves += 1; } else { xs.nodes_d3 += 1; }
    let mut ib = 0;
    for (i, b) in ch.balls.iter().enumerate() { if b.r > ch.balls[ib].r { ib = i; } }
    let tau = tau_of(p, &ch, &ch.balls[ib].t);
    if use_splus && splus_dead(p, cc, &tau) {
        xs.dead_splus += 1;
        if let Some(o) = out.as_mut() { o.push_str(&format!("DEAD {}\n", vfmt(&tau[..p.m]))); }
        return;
    }
    if ch.m == 2 {
        if let Some(o) = out.as_mut() {
            let y = bezout_vec(cc, p.m);
            o.push_str(&format!("LEAF M {} Y {}", mfmt(&mm), vfmt(&y[..p.m])));
        }
        leaf_x(&ch, xs, use_u, use_rp, out);
    } else {
        let sv = survivors_x(&ch, xs, use_u, use_rp);
        if let Some(o) = out.as_mut() {
            let y = bezout_vec(cc, p.m);
            let jd = jdata(&ch);
            let (cn, cd) = c_num_den(n - ch.k - 1);
            let rmax = rmax_of(&ch);
            let bx: Vec<i64> = (0..ch.m).map(|i| box_bound(&ch, i, rmax, cn, cd)).collect();
            o.push_str(&format!("NODE M {} Y {} J {} BALLS {} BOX {}\n", mfmt(&mm), vfmt(&y[..p.m]),
                jd.iter().map(|(j, y)| format!("{}:{}", j, vfmt(y))).collect::<Vec<_>>().join(" "),
                ch.balls.iter().map(|b| format!("{},{}", vfmt(&b.t[..ch.m]), b.r)).collect::<Vec<_>>().join(" "), vfmt(&bx)));
        }
        for c2 in sv.iter() { child_x(&ch, c2, cfg, xs, use_u, use_rp, out, use_splus); }
        if let Some(o) = out.as_mut() { o.push_str("ENDNODE\n"); }
    }
}

fn rep_x(nd: &Node, h1: &V, h2: &V, cfg: &Cfg, xs: &mut XS, use_u: bool, use_rp: bool, use_splus: bool, want: bool) -> String {
    let n = nd.n;
    let mut out: Option<String> = if want { Some(String::new()) } else { None };
    let sv = survivors_x(nd, xs, use_u, use_rp);
    if let Some(o) = out.as_mut() {
        let rows: Vec<Vec<i64>> = (0..nd.m).map(|i| nd.b[i][..n].to_vec()).collect();
        let jd = jdata(nd);
        let (cn, cd) = c_num_den(n - nd.k - 1);
        let rmax = rmax_of(nd);
        let bx: Vec<i64> = (0..nd.m).map(|i| box_bound(nd, i, rmax, cn, cd)).collect();
        o.push_str(&format!("REP H1 {} H2 {} B {} E {} J {} BALLS {} BOX {}\n", vfmt(&h1[..n]), vfmt(&h2[..n]), mfmt(&rows), vfmt(&nd.e[..n]),
            jd.iter().map(|(j, y)| format!("{}:{}", j, vfmt(y))).collect::<Vec<_>>().join(" "),
            nd.balls.iter().map(|b| format!("{},{}", vfmt(&b.t[..nd.m]), b.r)).collect::<Vec<_>>().join(" "), vfmt(&bx)));
    }
    for c in sv.iter() { child_x(nd, c, cfg, xs, use_u, use_rp, &mut out, use_splus); }
    out.unwrap_or_default()
}

fn run_exact(n: usize, threads: usize, cfg: &Cfg, depth2: &Vec<Node>, d2h: &Vec<(V, V)>, t0: Instant) {
    let use_u = envu("YGB_U") > 0;
    let use_rp = envu("YGB_RP") > 0;
    let use_sp = envu("YGB_SP") > 0;
    let certp = std::env::var("YGB_CERT").ok();
    let want = certp.is_some();
    let next = AtomicUsize::new(0);
    let total = Mutex::new(XS::default());
    let texts: Mutex<Vec<(usize, String)>> = Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut xs = XS::default();
                let mut loc = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    if i >= depth2.len() { break; }
                    let t = rep_x(&depth2[i], &d2h[i].0, &d2h[i].1, cfg, &mut xs, use_u, use_rp, use_sp, want);
                    if want {
                        if let Ok(dir) = std::env::var("YGB_CERTDIR") {
                            std::fs::write(format!("{}/R{:05}.txt", dir, i), &t).unwrap();
                        } else { loc.push((i, t)); }
                    }
                }
                texts.lock().unwrap().extend(loc);
                xs_merge(&mut total.lock().unwrap(), xs);
            });
        }
    });
    let xs = total.into_inner().unwrap();
    println!("EXACT n={} U={} RP={} SP={} reps={} seconds={:.1}", n, use_u, use_rp, use_sp, depth2.len(), t0.elapsed().as_secs_f64());
    println!("interior-node enumeration (children of rank>=3 nodes): nodes {} empty-shell {} in-ellipsoid {} interior(fail R) {} shell {} shell-lines {} R+kill {} Ukill {} Skill {} survivors {} lean-box-points {}",
        xs.nodes_enum, xs.nodes_empty_shell, xs.enum_in_ell, xs.interior, xs.shell, xs.lines_shell, xs.k_rplus, xs.k_u, xs.k_s, xs.surv, xs.box_pts);
    println!("children: non-admissible {} critical {} leaves(with ball) {} depth3-nodes(with ball) {} dead-by-S+ {}", xs.nadm, xs.crit, xs.leaves, xs.nodes_d3, xs.dead_splus);
    println!("leaf stage: leaves-processed-with-cands {} cands(R,ball) {} R+kill {} Ukill {} candidates(after R+,U) {} poly-kill {} lines-left {} (S-ball lines {}) witness {} Z {} found {} poly-failed-leaves {}",
        xs.leaf_with_cands, xs.leaf_cands, xs.leaf_k_rplus, xs.leaf_k_u, xs.leaf_cands_after, xs.leaf_poly_kill, xs.leaf_lines, xs.leaf_lines_s, xs.leaf_wit, xs.leaf_z, xs.leaf_found, xs.leaf_poly_fail);
    println!("lean leaf box points: polygon∩ellipse {} ; ellipse-only {} ; exact parallelogram points {} ; width<1 candidates {} ; lattice points of (width<1 and ellipse) {}", xs.leaf_pbox_pts, xs.leaf_ellbox_pts, xs.leaf_par_pts, xs.leaf_width1, xs.leaf_polar_pts);
    println!("cross-check R+ exact vs f64 kz disagreements {} ; found-but-not-ML<1/n {}", xs.xchk_bad, xs.wcheck_bad);
    let mut fl: Vec<&Vec<i64>> = xs.found.iter().collect();
    fl.sort();
    println!("found_distinct {}", fl.len());
    for v in fl { println!("FOUND {:?}", v); }
    if !xs.crit_forms.is_empty() {
        let ps = perms(n);
        let mut classes: HashMap<Vec<Vec<i64>>, u64> = HashMap::new();
        let mut raw: HashMap<Vec<Vec<i64>>, u64> = HashMap::new();
        for f in xs.crit_forms.iter() { *raw.entry(hnf(f.clone(), n)).or_insert(0) += 1; }
        for (f, cnt) in raw.iter() { *classes.entry(canon_lattice(f, n, &ps)).or_insert(0) += cnt; }
        println!("critical leaves {} classes {}", xs.crit, classes.len());
        let mut cl: Vec<_> = classes.iter().collect();
        cl.sort();
        for (f, cnt) in cl { println!("CRIT class x{}: {:?}", cnt, f); }
    }
    if let Some(p) = certp {
        let mut tx = texts.into_inner().unwrap();
        tx.sort_by_key(|x| x.0);
        let mut s = format!("GEN v1 n={} U={} RP={} SP={} reps={}\n", n, use_u as u8, use_rp as u8, use_sp as u8, tx.len());
        for (_, t) in tx.iter() { s.push_str(t); }
        s.push_str("END\n");
        std::fs::write(&p, s).unwrap();
        println!("certificate written to {}", p);
    }
}

// ---------------- independent brute-force flag check (exact integers) ----------------
fn det_gram(hs: &[Vec<i64>]) -> i128 {
    let k = hs.len();
    let g: Vec<Vec<i128>> = (0..k).map(|i| (0..k).map(|j| hs[i].iter().zip(&hs[j]).map(|(a, b)| *a as i128 * *b as i128).sum()).collect()).collect();
    det_generic(&g)
}

// all flags of v (all tie choices), vectors in the box |h_i| <= bnd; returns list of flags h_1..h_{n-1}
fn all_flags(v: &[i64], bnd: i64) -> Vec<Vec<Vec<i64>>> {
    let n = v.len();
    let mut rel: Vec<Vec<i64>> = Vec::new();
    let mut cur = vec![-bnd; n - 1];
    loop {
        let dot: i64 = (0..n - 1).map(|i| cur[i] * v[i]).sum();
        if dot % v[n - 1] == 0 {
            let last = -dot / v[n - 1];
            if last.abs() <= bnd {
                let mut h = cur.clone();
                h.push(last);
                if h.iter().any(|&x| x != 0) {
                    let f = *h.iter().find(|&&x| x != 0).unwrap();
                    if f > 0 { rel.push(h); }
                }
            }
        }
        let mut i = 0;
        loop { if i == n - 1 { break; } cur[i] += 1; if cur[i] > bnd { cur[i] = -bnd; i += 1; } else { break; } }
        if i == n - 1 { break; }
    }
    let mut out = Vec::new();
    fn rec(n: usize, rel: &Vec<Vec<i64>>, fl: &mut Vec<Vec<i64>>, out: &mut Vec<Vec<Vec<i64>>>) {
        if fl.len() == n - 1 { out.push(fl.clone()); return; }
        let d0 = if fl.is_empty() { 1 } else { det_gram(fl) };
        let mut best: Option<i128> = None;
        let mut cands: Vec<Vec<i64>> = Vec::new();
        for h in rel.iter() {
            fl.push(h.clone());
            let d = det_gram(fl);
            fl.pop();
            if d <= 0 { continue; }
            // |pi(h)|^2 = d / d0 ; d0 fixed at this level
            match best { None => { best = Some(d); cands = vec![h.clone()]; } Some(b) => { if d < b { best = Some(d); cands = vec![h.clone()]; } else if d == b { cands.push(h.clone()); } } }
        }
        let _ = d0;
        // distinct chains only: dedupe candidates by the HNF of span(L_k, h)
        let mut seen: HashSet<Vec<Vec<i64>>> = HashSet::new();
        for h in cands.iter() {
            let mut rows = fl.clone(); rows.push(h.clone());
            if !seen.insert(hnf(rows, n)) { continue; }
            fl.push(h.clone()); rec(n, rel, fl, out); fl.pop(); if out.len() > 200 { return; }
        }
    }
    rec(n, &rel, &mut Vec::new(), &mut out);
    out
}

// R+ in definition form: mu = <h_{k+1}, g_k>/m_k, g_k = pi_{L_{k-1}}(h_k); check m_{k+1} >= (1 - ||mu||^2) m_k exactly.
// <pi_L x, pi_L y> = det[[G_L, L.y],[x.L, x.y]] / det G_L.  `variant`: 0 = R+, 1 = wrong rule m_{k+1} >= m_k, 2 = wrong rule (1-||mu||^2/4)
fn rplus_def_ok(fl: &[Vec<i64>], k: usize, variant: u8) -> bool {
    // levels: k >= 1 (1-based): compare m_{k+1} and m_k ; L_{k-1} = span(h_1..h_{k-1})
    let lk1: Vec<Vec<i64>> = fl[..k - 1].to_vec();
    let dl = if lk1.is_empty() { 1 } else { det_gram(&lk1) };
    let inner = |x: &Vec<i64>, y: &Vec<i64>| -> i128 {
        // det of bordered Gram
        let m = lk1.len();
        let mut g = vec![vec![0i128; m + 1]; m + 1];
        let all: Vec<&Vec<i64>> = lk1.iter().collect();
        let dotp = |a: &Vec<i64>, b: &Vec<i64>| -> i128 { a.iter().zip(b).map(|(p, q)| *p as i128 * *q as i128).sum() };
        for i in 0..m { for j in 0..m { g[i][j] = dotp(all[i], all[j]); } g[i][m] = dotp(all[i], y); g[m][i] = dotp(x, all[i]); }
        g[m][m] = dotp(x, y);
        det_generic(&g)
    };
    let hk = &fl[k - 1];
    let hk1 = &fl[k];
    let mk_num = inner(hk, hk); // m_k = mk_num / dl
    let ip = inner(hk1, hk);    // <pi h_{k+1}, pi h_k> * dl
    // mu = ip / mk_num
    let mut lk: Vec<Vec<i64>> = fl[..k].to_vec();
    let dk = det_gram(&lk);
    lk.push(hk1.clone());
    let mk1_num = det_gram(&lk); // m_{k+1} = mk1_num / dk
    // ||mu|| = a / mk_num, a = dist(ip, mk_num Z)
    let r = ip.rem_euclid(mk_num);
    let a = r.min(mk_num - r);
    // m_{k+1} >= (1 - a^2/mk^2) m_k  <=>  mk1_num/dk >= (mk_num^2 - a^2)/(mk_num dl)
    let lhs = mk1_num * mk_num * dl;
    match variant {
        0 => lhs >= (mk_num * mk_num - a * a) * dk,
        1 => lhs >= mk_num * mk_num * dk,
        _ => 4 * lhs >= (4 * mk_num * mk_num - a * a) * dk,
    }
}

fn flagcheck(n: usize, bmax: i64, bnd: i64) {
    let mut tuples: Vec<Vec<i64>> = Vec::new();
    fn rec(n: usize, bmax: i64, cur: &mut Vec<i64>, out: &mut Vec<Vec<i64>>) {
        if cur.len() == n { if gcd_all(cur) == 1 { out.push(cur.clone()); } return; }
        let lo = cur.last().map(|x| x + 1).unwrap_or(1);
        for x in lo..=bmax { cur.push(x); rec(n, bmax, cur, out); cur.pop(); }
    }
    rec(n, bmax, &mut Vec::new(), &mut tuples);
    let (mut levels, mut v0, mut v1, mut v2, mut gen_bad, mut rold_bad, mut flags) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    for vs in tuples.iter() {
        let fls = all_flags(vs, bnd);
        for fl in fls.iter() {
            flags += 1;
            // generator form along the node chain
            let mut node = root_node(n);
            for k in 0..n - 1 {
                let h = &fl[k];
                let mut c = [0i64; MX];
                for i in 0..node.m { c[i] = (0..n).map(|x| h[x] * node.b[i][x]).sum(); }
                let nn = quad_n(&node, &c);
                if k >= 1 {
                    levels += 1;
                    if !rplus_def_ok(fl, k, 0) { v0 += 1; }
                    if !rplus_def_ok(fl, k, 1) { v1 += 1; }
                    if !rplus_def_ok(fl, k, 2) { v2 += 1; }
                    if !rplus_ok(&node, &c, nn) { gen_bad += 1; }
                    if !r_ok(&node, nn) { rold_bad += 1; }
                    // agreement of the two forms
                    if rplus_ok(&node, &c, nn) != rplus_def_ok(fl, k, 0) { println!("FORM DISAGREE v={:?} k={}", vs, k); }
                }
                if k < n - 2 { let (ch, _) = make_child(&node, &c); node = ch; }
            }
        }
    }
    println!("FLAGCHECK n={} entries<= {} box {} tuples {} flags {} levels {} : R+ definition violations {} ; generator integer-form R+ violations {} ; old (R) violations {} ; WRONG rule m_(k+1)>=m_k violations {} ; WRONG rule (1-||mu||^2/4) violations {}",
        n, bmax, bnd, tuples.len(), flags, levels, v0, gen_bad, rold_bad, v1, v2);
}

// exact flags of a tuple and the class of the leaf L_{n-2}^perp
fn leafclass(vs: &Vec<i64>, bnd: i64) {
    let n = vs.len();
    let fls = all_flags(vs, bnd);
    let ps = perms(n);
    let mut targets: Vec<(&str, Vec<Vec<i64>>)> = Vec::new();
    if n == 6 {
        targets.push(("UA", vec![vec![1, 2, 3, 4, 5, 0], vec![0, 0, 0, 0, 0, 1]]));
        targets.push(("UB", vec![vec![1, 3, 4, 5, 9, 0], vec![0, 0, 0, 0, 0, 1]]));
        targets.push(("UC", vec![vec![1, 0, 1, 2, 3, 3], vec![0, 1, 1, 1, 1, 2]]));
    }
    if n == 5 {
        targets.push(("T(1,2,3,4)xT", vec![vec![1, 2, 3, 4, 0], vec![0, 0, 0, 0, 1]]));
        targets.push(("T(1,3,4,7)xT", vec![vec![1, 3, 4, 7, 0], vec![0, 0, 0, 0, 1]]));
    }
    let tc: Vec<(&str, Vec<Vec<i64>>)> = targets.iter().map(|(s, r)| (*s, canon_lattice(&hnf(r.clone(), n), n, &ps))).collect();
    println!("LEAFCLASS v={:?}: {} flag(s) (all tie choices, box {})", vs, fls.len(), bnd);
    for fl in fls.iter() {
        let mut node = root_node(n);
        for k in 0..n - 2 {
            let h = &fl[k];
            let mut c = [0i64; MX];
            for i in 0..node.m { c[i] = (0..n).map(|x| h[x] * node.b[i][x]).sum(); }
            let (ch, _) = make_child(&node, &c);
            node = ch;
        }
        let rows: Vec<Vec<i64>> = (0..2).map(|i| node.b[i][..n].to_vec()).collect();
        let cf = canon_lattice(&hnf(rows.clone(), n), n, &ps);
        let hit: Vec<&str> = tc.iter().filter(|(_, c)| *c == cf).map(|(s, _)| *s).collect();
        println!("  flag {:?} -> leaf lattice {:?} critical class {:?}", fl, rows, hit);
        if std::env::var("YGB_ONEFLAG").is_ok() { break; }
    }
}
