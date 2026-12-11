// cert2lean6: read per-rep GEN certificate files (ygb_gen6 with YGB_CERTDIR, n = 6) and write Lean modules for
// Sext6/Gen6/Check6.lean.  Lane C, 2026-12-10.
// usage: cert2lean6 CERTDIR OUTDIR FIRST LAST MAXCOST [stats]
//   reps FIRST..=LAST; header groups of reps; work modules (slices + child chunks) packed by cost <= MAXCOST.
//   "stats": no Lean output, print per-rep costs only.
// Derived data (Gram, adjugate, det, adj beta, weights, right inverses, fast records) is computed here in exact
// i128 and re-verified by the Lean checker; nothing here is trusted.
use std::fmt::Write as _;

const N: usize = 6;
fn pv(s: &str) -> Vec<i64> { s.split(',').map(|x| x.parse().unwrap()).collect() }
fn pm(s: &str) -> Vec<Vec<i64>> { s.split(';').map(pv).collect() }
fn dot(a: &[i64], b: &[i64]) -> i128 { a.iter().zip(b).map(|(x, y)| *x as i128 * *y as i128).sum() }
fn li<T: ToString>(v: &[T]) -> String { format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")) }
fn lm<T: ToString>(m: &[Vec<T>]) -> String { format!("[{}]", m.iter().map(|r| li(r)).collect::<Vec<_>>().join(", ")) }
fn pn(x: i128) -> String { format!("({}, {})", x.max(0), (-x).max(0)) }

fn det(m: &[Vec<i128>]) -> i128 {
    let k = m.len();
    if k == 0 { return 1; }
    let mut s = 0i128;
    for j in 0..k {
        if m[0][j] == 0 { continue; }
        let sub: Vec<Vec<i128>> = m[1..].iter().map(|r| r.iter().enumerate().filter(|(c, _)| *c != j).map(|(_, x)| *x).collect()).collect();
        let t = m[0][j] * det(&sub);
        if j % 2 == 0 { s += t } else { s -= t }
    }
    s
}
fn adjm(m: &[Vec<i128>]) -> Vec<Vec<i128>> {
    let k = m.len();
    let mut a = vec![vec![0i128; k]; k];
    for i in 0..k { for j in 0..k {
        let sub: Vec<Vec<i128>> = m.iter().enumerate().filter(|(r, _)| *r != j).map(|(_, r)| r.iter().enumerate().filter(|(c, _)| *c != i).map(|(_, x)| *x).collect()).collect();
        let d = det(&sub);
        a[i][j] = if (i + j) % 2 == 0 { d } else { -d };
    } }
    a
}
fn gram(b: &[Vec<i64>]) -> Vec<Vec<i128>> { b.iter().map(|r| b.iter().map(|s| dot(r, s)).collect()).collect() }

fn right_inv(b: &[Vec<i64>]) -> Vec<Vec<i128>> {
    let r = b.len(); let n = N;
    let mut m: Vec<Vec<i128>> = b.iter().map(|row| row.iter().map(|&x| x as i128).collect()).collect();
    let mut u: Vec<Vec<i128>> = (0..n).map(|i| (0..n).map(|j| if i == j { 1 } else { 0 }).collect()).collect();
    for i in 0..r {
        for j in i + 1..n {
            while m[i][j] != 0 {
                let q = m[i][i].div_euclid(m[i][j]);
                for row in m.iter_mut() { row[i] -= q * row[j]; }
                for row in u.iter_mut() { row[i] -= q * row[j]; }
                for row in m.iter_mut() { row.swap(i, j); }
                for row in u.iter_mut() { row.swap(i, j); }
            }
        }
        assert!(m[i][i] == 1 || m[i][i] == -1, "lattice not primitive");
    }
    let mut hi = vec![vec![0i128; r]; r];
    for i in 0..r {
        hi[i][i] = m[i][i];
        for j in (0..i).rev() {
            let s: i128 = (j..i).map(|k| m[i][k] * hi[k][j]).sum();
            hi[i][j] = -s * m[i][i];
        }
    }
    let x: Vec<Vec<i128>> = (0..n).map(|a| (0..r).map(|c| (0..r).map(|k| u[a][k] * hi[k][c]).sum()).collect()).collect();
    for i in 0..r { for c in 0..r {
        let v: i128 = (0..n).map(|a| b[i][a] as i128 * x[a][c]).sum();
        assert_eq!(v, if i == c { 1 } else { 0 }, "right inverse failed");
    } }
    x
}
fn rowcomb(mm: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    mm.iter().map(|r| (0..N).map(|x| (0..b.len()).map(|i| r[i] * b[i][x]).sum()).collect()).collect()
}
fn veccomb(y: &[i64], b: &[Vec<i64>]) -> Vec<i64> { (0..N).map(|x| (0..b.len()).map(|i| y[i] * b[i][x]).sum()).collect() }

struct Lvl { cn: i128, cd: i128, sq: i128, s3: i128 }
const LREP: Lvl = Lvl { cn: 111, cd: 27, sq: 7, s3: 9 };
const LNODE: Lvl = Lvl { cn: 21, cd: 9, sq: 1, s3: 3 };
const P60: i128 = 1i128 << 60;

/// node-level data: returns (g, adj, D, ab, wn, NF literal)
fn nodedata(b: &[Vec<i64>], e: &[i64], dm: i128, balls: &[(Vec<i64>, i128)], l: &Lvl, jv: &[(usize, Vec<i64>)]) -> (Vec<Vec<i128>>, Vec<Vec<i128>>, i128, Vec<i128>, Vec<i128>, String) {
    let m = b.len();
    let g = gram(b);
    let d = det(&g);
    let a = adjm(&g);
    let beta: Vec<i128> = (0..m).map(|r| dot(&b[r], e)).collect();
    let ab: Vec<i128> = (0..m).map(|r| (0..m).map(|s| a[r][s] * beta[s]).sum()).collect();
    let wn: Vec<i128> = (0..N).map(|j| (0..m).map(|r| (0..m).map(|s| b[r][j] as i128 * a[r][s] * b[s][j] as i128).sum::<i128>()).sum()).collect();
    let r = balls.iter().map(|x| x.1).max().unwrap();
    let mut adjt = Vec::new();
    for i in 0..m { for j in i..m { let a2 = if i == j { a[i][j] } else { 2 * a[i][j] }; adjt.push(format!("({}, {}, {}, {})", a2.max(0), (-a2).max(0), i, j)); } }
    let bs: Vec<String> = balls.iter().map(|(t, rr)| format!("({}, {})", li(&t.iter().map(|x| format!("({}, 0)", x)).collect::<Vec<_>>()), l.s3 * rr * rr)).collect();
    let pl = |v: &[i64]| format!("[{}]", v.iter().map(|x| pn(*x as i128)).collect::<Vec<_>>().join(", "));
    let uy: Vec<String> = jv.iter().map(|(_, y)| pl(y)).collect();
    let ub: Vec<String> = b.iter().map(|row| pl(&jv.iter().map(|(j, _)| row[*j]).collect::<Vec<_>>())).collect();
    let nf = format!("⟨[{}], [{}], {}, {}, {}, {}, {}, {}, {}, {}, [{}], [{}], [{}]⟩", adjt.join(", "), ab.iter().map(|x| pn(*x)).collect::<Vec<_>>().join(", "),
        d, dm, 4 * l.cd * r * r, l.cn * d * P60, 3 * d * d, d * d, l.sq * d * P60, l.s3 * d, bs.join(", "), uy.join(", "), ub.join(", "));
    (g, a, d, ab, wn, nf)
}

fn parse_j(t: &[&str], i: &mut usize, stop: &str) -> Vec<String> {
    let mut js = Vec::new();
    while t[*i] != stop { let (j, y) = t[*i].split_once(':').unwrap(); js.push(format!("({}, {})", j, li(&pv(y)))); *i += 1; }
    js
}
fn parse_jv(t: &[&str], mut i: usize, stop: &str) -> Vec<(usize, Vec<i64>)> {
    let mut js = Vec::new();
    while t[i] != stop { let (j, y) = t[i].split_once(':').unwrap(); js.push((j.parse().unwrap(), pv(y))); i += 1; }
    js
}
fn parse_balls(t: &[&str], i: &mut usize, stop: &str) -> Vec<(Vec<i64>, i128)> {
    let mut v = Vec::new();
    while t[*i] != stop { let w = pv(t[*i]); let k = w.len(); v.push((w[..k - 1].to_vec(), w[k - 1] as i128)); *i += 1; }
    v.sort_by(|a, b| b.1.cmp(&a.1));
    v
}
fn balls_lit(bl: &[(Vec<i64>, i128)]) -> String { format!("[{}]", bl.iter().map(|(t, r)| format!("⟨{}, {}⟩", li(t), r)).collect::<Vec<_>>().join(", ")) }

/// leaf literal (child of a depth-3 node with basis nb, det nd); returns (text with @LINES@, cost)
fn leaf_lit(t: &[&str], nb: &[Vec<i64>], nd: i128) -> (String, u64) {
    let mm = pm(t[4]); let y = pv(t[6]);
    let mut i = 8;
    let js = parse_j(t, &mut i, "BALL");
    let bl = pv(t[i + 1]);
    let kap = pv(t[i + 3]); let q = t[i + 5];
    i += 7; let mut pts: Vec<(i128, i128)> = Vec::new();
    while t[i] != "PBOX" { let v = pv(t[i]); pts.push((v[0] as i128, v[1] as i128)); i += 1; }
    let e1: i128 = t[i + 1].parse().unwrap(); let e2: i128 = t[i + 2].parse().unwrap(); let pp = pv(t[i + 4]);
    let cost = ((2 * e1 + 1) * (2 * e2 + 1)) as u64;
    let bp = rowcomb(&mm, nb);
    let g11 = dot(&bp[0], &bp[0]); let g12 = dot(&bp[0], &bp[1]); let g22 = dot(&bp[1], &bp[1]);
    let ep = veccomb(&y, nb);
    let be0 = dot(&bp[0], &ep); let be1 = dot(&bp[1], &ep);
    let ab0 = g22 * be0 - g12 * be1; let ab1 = -g12 * be0 + g11 * be1;
    let dl = g11 * g22 - g12 * g12;
    let qn: i128 = q.parse().unwrap();
    let mx = pts.iter().map(|p| p.0.abs()).max().unwrap(); let my = pts.iter().map(|p| p.1.abs()).max().unwrap();
    let off = qn * (1 + (e1 * mx + e2 * my) / qn);
    let r = bl[2] as i128;
    let p2 = |x: i128| format!("{}, {}", x.max(0), (-x).max(0));
    let lfast = format!("⟨{}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, [{}]⟩",
        p2(g22), p2(-g12), p2(g11), p2(ab0), p2(ab1), dl, nd, 4 * r * r, dl * P60, 3 * dl * dl, dl * dl, qn, off,
        pts.iter().map(|p| format!("({}, {}, {}, {})", p.0.max(0), (-p.0).max(0), p.1.max(0), (-p.1).max(0))).collect::<Vec<_>>().join(", "));
    (format!(".leaf {{ M := {}, y := {}, J := [{}], ball := ⟨{}, {}⟩, kap := {}, q := {}, poly := [{}], e1 := {}, e2 := {}, pp := {}, X := {}, fast := {}, lines := @LINES@ }}",
        lm(&mm), li(&y), js.join(", "), li(&bl[..2]), bl[2], li(&kap), q, pts.iter().map(|p| format!("({}, {})", p.0, p.1)).collect::<Vec<_>>().join(", "),
        e1, e2, li(&pp), lm(&right_inv(&bp)), lfast), cost)
}

struct RepOut { bx: Vec<i64>, hdr: String, cs: Vec<String>, b0: u64, slice_cost: u64, kids: Vec<(String, u64, Vec<u64>)>, nleaves: u64, nnodes: u64, npts: u64, nlines: u64, lpts: u64, replines: u64 }

fn parse_rep(text: &str) -> RepOut {
    let mut lines = text.lines().peekable();
    let t: Vec<&str> = lines.next().unwrap().split_whitespace().collect();
    assert_eq!(t[0], "REP");
    let h1 = pv(t[2]); let h2 = pv(t[4]); let b = pm(t[6]); let e = pv(t[8]);
    let mut i = 10;
    let jv = parse_jv(&t, i, "BALLS");
    let js = parse_j(&t, &mut i, "BALLS"); i += 1;
    let balls = parse_balls(&t, &mut i, "BOX");
    let bx = pv(t[i + 1]);
    let dm = dot(&h1, &h1);
    let (g, a, d, ab, wn, nf) = nodedata(&b, &e, dm, &balls, &LREP, &jv);
    let hdr = format!("{{ h1 := {}, h2 := {}, b := {}, e := {}, g := {}, adj := {}, D := {}, Dm := {}, ab := {}, wn := {}, J := [{}], balls := {}, B := {}, X := {}, fast := {} }}",
        li(&h1), li(&h2), lm(&b), li(&e), lm(&g), lm(&a), d, dm, li(&ab), li(&wn), js.join(", "), balls_lit(&balls), li(&bx), lm(&right_inv(&b)), nf);
    let slice_cost: u64 = bx[1..].iter().map(|x| (2 * x + 1) as u64).product();
    let replines: u64 = (bx[0] as u64 + 1) * ((2 * bx[1] + 1) * (2 * bx[2] + 1)) as u64;
    let mut out = RepOut { bx: bx.clone(), hdr, cs: Vec::new(), b0: bx[0] as u64, slice_cost, kids: Vec::new(), nleaves: 0, nnodes: 0, npts: 0, nlines: 0, lpts: 0, replines };
    // node state
    struct NS { head: String, kids: Vec<String>, b: Vec<Vec<i64>>, d: i128, cost: u64, kc: Vec<u64> }
    let mut node: Option<NS> = None;
    let mut leaf: Option<(String, Vec<String>)> = None; // pending child3 leaf
    let flush_leaf = |leaf: &mut Option<(String, Vec<String>)>, node: &mut Option<NS>| {
        if let Some((h, ls)) = leaf.take() { node.as_mut().unwrap().kids.push(h.replace("@LINES@", &format!("[{}]", ls.join(", ")))); }
    };
    for line in lines {
        let t: Vec<&str> = line.split_whitespace().collect();
        if t.is_empty() { continue; }
        match t[0] {
            "C" => {
                let c = pv(t[1]);
                out.cs.push(li(&c));
                match t[2] {
                    "DEAD" => out.kids.push((format!("⟨{}, .dead {}⟩", li(&c), li(&pv(t[3]))), 1, vec![])),
                    "NADM" => out.kids.push((format!("⟨{}, .nadm {}⟩", li(&c), lm(&pm(t[4]))), 1, vec![])),
                    "NODE" => {
                        let mm = pm(t[4]); let y = pv(t[6]);
                        let mut i = 8;
                        let jv = parse_jv(&t, i, "BALLS");
                        let js = parse_j(&t, &mut i, "BALLS"); i += 1;
                        let nb = parse_balls(&t, &mut i, "BOX");
                        let nbx = pv(t[i + 1]);
                        let b3 = rowcomb(&mm, &b); let e3 = veccomb(&y, &b);
                        let (g3, a3, d3, ab3, wn3, nf3) = nodedata(&b3, &e3, d, &nb, &LNODE, &jv);
                        let fl = |m: &Vec<Vec<i128>>| li(&m.iter().flatten().cloned().collect::<Vec<_>>());
                        let head = format!("{{ M := {}, y := {}, b := {}, e := {}, g := {}, adj := {}, D := {}, ab := {}, wn := {}, J := [{}], balls := {}, B := {}, X := {}, fast := {}, children := @KIDS@ }}",
                            lm(&mm), li(&y), lm(&b3), li(&e3), fl(&g3), fl(&a3), d3, li(&ab3), li(&wn3), js.join(", "), balls_lit(&nb), li(&nbx), lm(&right_inv(&b3)), nf3);
                        let cost: u64 = (nbx.iter().map(|x| (2 * x + 1) as u64).product::<u64>() + 1) / 2;
                        node = Some(NS { head: format!("⟨{}, .node {}⟩", li(&c), head), kids: Vec::new(), b: b3, d: d3, cost, kc: Vec::new() });
                        out.nnodes += 1; out.npts += cost; out.nlines += (nbx[0] * (2 * nbx[1] + 1) + nbx[1] + 1) as u64;
                    }
                    k => panic!("bad rep child kind {}", k),
                }
            }
            "D" => {
                flush_leaf(&mut leaf, &mut node);
                let c = pv(t[1]);
                let ns = node.as_mut().unwrap();
                match t[2] {
                    "DEAD" => { ns.kids.push(format!("⟨{}, .dead {}⟩", li(&c), li(&pv(t[3])))); ns.kc.push(1); }
                    "CRIT" => { ns.kids.push(format!("⟨{}, .crit {}⟩", li(&c), lm(&pm(t[4])))); ns.kc.push(1); }
                    "NADM" => { ns.kids.push(format!("⟨{}, .nadm {}⟩", li(&c), lm(&pm(t[4])))); ns.kc.push(1); }
                    "LEAF" => {
                        let (s, cst) = leaf_lit(&t, &ns.b, ns.d);
                        ns.kc.push((cst + 1) / 2); out.nleaves += 1; out.lpts += (cst + 1) / 2;
                        leaf = Some((format!("⟨{}, {}⟩", li(&c), s), Vec::new()));
                    }
                    k => panic!("bad node child kind {}", k),
                }
            }
            "L" => {
                let r = match t[3] { "W" => format!(".W {} {}", t[4], t[5]), "Z" => ".Z".to_string(), "F" => ".F".to_string(), _ => panic!() };
                leaf.as_mut().unwrap().1.push(format!("⟨{}, {}, {}⟩", t[1], t[2], r));
            }
            "ENDNODE" => {
                flush_leaf(&mut leaf, &mut node);
                let ns = node.take().unwrap();
                out.kids.push((ns.head.replace("@KIDS@", &format!("[{}]", ns.kids.join(",\n      "))), ns.cost, ns.kc));
            }
            _ => panic!("bad line {}", line),
        }
    }
    assert!(node.is_none());
    out
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dir = &a[1]; let outdir = &a[2];
    let first: usize = a[3].parse().unwrap(); let last: usize = a[4].parse().unwrap();
    let maxcost: u64 = a[5].parse().unwrap();
    let stats = a.get(6).map(|s| s == "stats").unwrap_or(false);
    let mcost: u64 = if stats { 0 } else { a[6].parse().unwrap() };
    let mut mods: Vec<String> = Vec::new();
    let mut costs = String::new();
    let mut tot = (0u64, 0u64, 0u64, 0u64, 0u64, 0usize);
    let mut tot6 = (0u64, 0u64, 0u64, 0u64);
    for ri in first..=last {
        let p = format!("{}/R{:05}.txt", dir, ri);
        let text = match std::fs::read_to_string(&p) { Ok(t) => t, Err(_) => continue };
        let r = parse_rep(&text);
        let kc: u64 = r.kids.iter().map(|k| k.1 + k.2.iter().sum::<u64>()).sum();
        let sc = r.slice_cost * (r.b0 + 1);
        writeln!(costs, "R{:05} slices {} slicecost {} kids {} kidcost {} nodes {} leaves {} replines {} nodepts {} nodelines {} leafpts {}", ri, r.b0 + 1, sc, r.kids.len(), kc, r.nnodes, r.nleaves, r.replines, r.npts, r.nlines, r.lpts).unwrap();
        tot6.0 += r.replines; tot6.1 += r.npts; tot6.2 += r.nlines; tot6.3 += r.lpts;
        tot.0 += sc; tot.1 += kc; tot.2 += r.nnodes; tot.3 += r.nleaves; tot.4 += r.kids.len() as u64; tot.5 += 1;
        if stats { continue; }
        // header module
        let ns = format!("Gen6.C.R{:05}", ri);
        let hm = format!("R{:05}H", ri);
        let hs = format!("import LRSpectrumFull.Sext6.Gen6.Check6\n\nnamespace {}\nopen Gen6\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\nnoncomputable def hdr : Rep6 := {}\n\nnoncomputable def cs : List (List Int) := [{}]\n\ntheorem top : (repTopOK hdr && kidsShapeOK hdr cs) = true := by decide +kernel\n\nend {}\n",
            ns, r.hdr, r.cs.join(", "), ns);
        std::fs::write(format!("{}/{}.lean", outdir, hm), hs).unwrap();
        mods.push(hm.clone());
        let imp = format!("import LRSpectrumFull.Sext6.Gen6.Shards.{}\nimport LRSpectrumFull.Sext6.Gen6.FastC6\n", hm);
        // work items (theorems, each <= maxcost points where possible), packed into modules <= mcost
        let mut items: Vec<(String, String, u64)> = Vec::new(); // (defs, theorems, cost)
        let b1 = r.bx[1]; let b2 = r.bx[2]; let b3 = r.bx[3];
        let rowc = ((2 * b2 + 1) * (2 * b3 + 1)) as u64;
        items.push((String::new(), "theorem x0y0 : x0y0OKF hdr cs = true := by decide +kernel\n".to_string(), (b3 + b2 * (2 * b3 + 1)) as u64));
        for x in 0..=r.b0 as i64 {
            let ys: Vec<i64> = if x == 0 { (1..=b1).collect() } else { (-b1..=b1).collect() };
            let per = std::cmp::max(1, (maxcost / rowc) as usize);
            for (q, blk) in ys.chunks(per).enumerate() {
                items.push((String::new(), format!("theorem x{}b{} : ({} : List Int).all (xyOKF hdr cs {}) = true := by decide +kernel\n", x, q, li(blk), x), rowc * blk.len() as u64));
            }
        }
        let mut xblocks: Vec<Vec<String>> = vec![Vec::new(); r.b0 as usize + 1];
        for x in 0..=r.b0 as i64 {
            let ys: Vec<i64> = if x == 0 { (1..=b1).collect() } else { (-b1..=b1).collect() };
            let per = std::cmp::max(1, (maxcost / rowc) as usize);
            for (q, blk) in ys.chunks(per).enumerate() { xblocks[x as usize].push(format!("{}|x{}b{}", li(blk), x, q)); }
        }
        let mut chunks: Vec<(usize, usize, Vec<(usize, usize, usize)>)> = Vec::new();
        let mut a0 = 0usize;
        while a0 < r.kids.len() {
            let mut b = 0usize; let mut c = 0u64;
            while a0 + b < r.kids.len() && b < 40 && (b == 0 || c + r.kids[a0 + b].1 <= maxcost) { c += r.kids[a0 + b].1; b += 1; }
            let body: Vec<String> = r.kids[a0..a0 + b].iter().map(|k| k.0.clone()).collect();
            let mut th = format!("theorem k{}t : chunkTopOKF hdr cs {} k{} = true := by decide +kernel\n", a0, a0, a0);
            let mut tc = c;
            let mut pcs: Vec<(usize, usize, usize)> = Vec::new();
            for i in 0..b {
                let kc = &r.kids[a0 + i].2;
                let mut s0 = 0usize;
                while s0 < kc.len() {
                    let mut l = 0usize; let mut cc = 0u64;
                    while s0 + l < kc.len() && (l == 0 || cc + kc[s0 + l] <= maxcost) { cc += kc[s0 + l]; l += 1; }
                    th.push_str(&format!("theorem k{}n{}l{} : kidLeavesOK k{} {} {} {} = true := by decide +kernel\n", a0, i, s0, a0, i, s0, l));
                    pcs.push((i, s0, l)); tc += cc; s0 += l;
                }
            }
            items.push((format!("noncomputable def k{} : List Child6 := [\n    {}]\n\n", a0, body.join(",\n    ")), th, tc));
            chunks.push((a0, b, pcs));
            a0 += b;
        }
        let mut wk = 0usize; let mut i = 0usize;
        while i < items.len() {
            let mut j = i; let mut c = 0u64;
            while j < items.len() && (j == i || c + items[j].2 <= mcost) { c += items[j].2; j += 1; }
            let nm = format!("R{:05}W{:03}", ri, wk);
            let mut s = format!("{}\nnamespace {}\nopen Gen6 Gen6.FastC\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n", imp, ns);
            for it in &items[i..j] { s.push_str(&it.0); s.push_str(&it.1); s.push('\n'); }
            s.push_str(&format!("end {}\n", ns));
            std::fs::write(format!("{}/{}.lean", outdir, nm), s).unwrap();
            writeln!(costs, "  {} items {} cost {}", nm, j - i, c).unwrap();
            mods.push(nm); wk += 1; i = j;
        }
        // assembly module: checkRep6 hdr cs kidsAll
        let am = format!("R{:05}A", ri);
        let xmod = std::env::var("EXTRA_MOD").ok();
        let mut s = String::from("import LRSpectrumFull.Sext6.Gen6.AsmF6\nimport LRSpectrumFull.Sext6.Gen6.SealedF\n");
        if let Some(m) = &xmod { s.push_str(&format!("import {}\n", m)); }
        for w in 0..wk { s.push_str(&format!("import LRSpectrumFull.Sext6.Gen6.Shards.R{:05}W{:03}\n", ri, w)); }
        s.push_str(&format!("\nnamespace {}\nopen Gen6 Gen6.FastC Gen6.AsmF\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n", ns));
        let (bb0, bb1, bb2, bb3) = (r.b0, r.bx[1], r.bx[2], r.bx[3]);
        for x in 0..=bb0 as usize {
            let bl = &xblocks[x];
            let h0 = if x == 0 { "fun _ => x0y0".to_string() } else { "fun h => absurd h (by decide)".to_string() };
            let hrows = if bl.is_empty() { "rfl".to_string() } else {
                let lists: Vec<String> = bl.iter().map(|t| format!("({} : List Int)", t.split('|').next().unwrap())).collect();
                let names: Vec<String> = bl.iter().map(|t| t.split('|').nth(1).unwrap().to_string()).collect();
                format!("by rw [show rowYs {} {} = {} from rfl]; simp only [List.all_append, Bool.and_self, {}]", x, bb1, lists.join(" ++ "), names.join(", "))
            };
            s.push_str(&format!("theorem s{} : sliceOKF hdr cs {} = true :=\n  slice_of_xy hdr cs {} {} {} {} {} rfl ({})\n    ({})\n    (by decide +kernel)\n\n", x, x, x, bb0, bb1, bb2, bb3, h0, hrows));
        }
        let xs: Vec<String> = (0..=bb0).map(|x| x.to_string()).collect();
        let sn: Vec<String> = (0..=bb0).map(|x| format!("s{}", x)).collect();
        s.push_str(&format!("theorem slices : (List.range (hdr.B.headD 0 + 1)).all (sliceOKF hdr cs) = true := by\n  rw [show List.range (hdr.B.headD 0 + 1) = [{}] from rfl]\n  simp only [List.all_cons, List.all_nil, Bool.and_true, {}]\n\n", xs.join(", "), sn.join(", ")));
        for (a, _b, pcs) in &chunks {
            let pl: Vec<String> = pcs.iter().map(|(i, s0, l)| format!("({}, {}, {})", i, s0, l)).collect();
            let pn: Vec<String> = pcs.iter().map(|(i, s0, _)| format!("k{}n{}l{}", a, i, s0)).collect();
            let ha = if pcs.is_empty() { "rfl".to_string() } else { format!("by simp only [List.all_cons, List.all_nil, Bool.and_true, {}]", pn.join(", ")) };
            s.push_str(&format!("theorem c{} : chunkOKF hdr cs {} k{} = true :=\n  chunkOKF_of_pieces hdr cs {} k{} [{}] k{}t (by decide +kernel)\n    ({})\n\n", a, a, a, a, a, pl.join(", "), a, ha));
        }
        let kn: Vec<String> = chunks.iter().map(|c| format!("k{}", c.0)).collect();
        let kall = if kn.is_empty() { "([] : List Child6)".to_string() } else { kn.join(" ++ (") + &")".repeat(kn.len() - 1) };
        s.push_str(&format!("noncomputable def kidsAll : List Child6 := {}\n\n", kall));
        // chain of chunkOK_append, from the last chunk back
        let mut chain = if chunks.is_empty() { "(by decide : chunkOKF hdr cs 0 ([] : List Child6) = true)".to_string() } else { format!("c{}", chunks[chunks.len() - 1].0) };
        for j in (0..chunks.len().saturating_sub(1)).rev() {
            let (a, _, _) = &chunks[j]; let an = chunks[j + 1].0;
            let rest = kn[j + 1..].join(" ++ (") + &")".repeat(kn.len() - j - 2);
            chain = format!("(chunkOKF_append hdr cs {} k{} ({}) c{} ((show {} + k{}.length = {} from rfl) ▸ {}))", a, a, rest, a, a, a, an, chain);
        }
        s.push_str(&format!("theorem chunks : chunkOKF hdr cs 0 kidsAll = true := {}\n\n", chain));
        s.push_str("theorem rep_ok : checkRep6F hdr cs kidsAll = true :=\n  checkRep6F_of hdr cs kidsAll top slices (by decide +kernel) chunks\n\n");
        s.push_str("/-- seal without the side checks (interface `Gen6.RepDoneF0`, SealedF.lean) -/\ntheorem done0 : RepDoneF0 (hdr.h1, hdr.h2) :=\n  RepDoneF0.mk' hdr cs kidsAll rep_ok\n\n");
        if xmod.is_some() {
            s.push_str("/-- seal: this rep is fully certified (interface `Gen6.RepDoneF`, SealedF.lean) -/\ntheorem done : RepDoneF kidExtra6 (hdr.h1, hdr.h2) :=\n  RepDoneF.mk' hdr cs kidsAll rep_ok (by decide +kernel)\n\n");
        }
        s.push_str(&format!("end {}\n", ns));
        std::fs::write(format!("{}/{}.lean", outdir, am), s).unwrap();
        mods.push(am);
    }
    writeln!(costs, "TOTAL reps {} slicecost {} kidcost {} nodes {} leaves {} kids {}", tot.5, tot.0, tot.1, tot.2, tot.3, tot.4).unwrap();
    std::fs::write(format!("{}/costs_{}_{}.txt", outdir, first, last), &costs).unwrap();
    if !stats { std::fs::write(format!("{}/modules_{}_{}.txt", outdir, first, last), mods.join("\n") + "\n").unwrap(); }
    eprintln!("TOTAL2 replines {} nodepts {} nodelines {} leafpts {}", tot6.0, tot6.1, tot6.2, tot6.3);
    writeln!(costs, "TOTAL2 replines {} nodepts {} nodelines {} leafpts {}", tot6.0, tot6.1, tot6.2, tot6.3).unwrap();
    std::fs::write(format!("{}/costs_{}_{}.txt", outdir, first, last), &costs).unwrap();
    eprintln!("TOTAL reps {} slicecost {} kidcost {} nodes {} leaves {} kids {}", tot.5, tot.0, tot.1, tot.2, tot.3, tot.4);
}
