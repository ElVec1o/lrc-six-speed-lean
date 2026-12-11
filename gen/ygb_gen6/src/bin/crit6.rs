// crit6: identification certificates for the critical leaves of the n = 6 certificate (lane C, 2026-12-10).
// usage: crit6 CERTDIR
// For every "D c CRIT M m" line (child of a depth-3 node of rep R): leaf basis bp = m * (M_node * b_rep) (2 x 6).
// Find a signed permutation (p, s) and U in GL2(Z) with  U * bp' = T,  bp'[r][i] = s_i * bp[r][p_i],
// T one of the three family lattices
//   UA: (1,2,3,4,5,0), (0,0,0,0,0,1)     UB: (1,3,4,5,9,0), (0,0,0,0,0,1)     UC: (1,0,1,2,3,3), (0,1,1,1,1,2)
// Then every line v = x * bp of the leaf satisfies  s_i v[p_i] = ((x U^-1) T)_i , a member of the family lattice.
fn pv(s: &str) -> Vec<i64> { s.split(',').map(|x| x.parse().unwrap()).collect() }
fn pm(s: &str) -> Vec<Vec<i64>> { s.split(';').map(pv).collect() }
fn comb(m: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    m.iter().map(|r| (0..b[0].len()).map(|x| (0..b.len()).map(|i| r[i] * b[i][x]).sum()).collect()).collect()
}
fn perms(n: usize) -> Vec<Vec<usize>> {
    if n == 0 { return vec![vec![]]; }
    let mut out = Vec::new();
    for p in perms(n - 1) { for k in 0..n { let mut q = p.clone(); q.insert(k, n - 1); out.push(q); } }
    out
}
fn find(bp: &[Vec<i64>], t: &[Vec<i64>], ps: &[Vec<usize>]) -> Option<(Vec<usize>, Vec<i64>, [[i64; 2]; 2])> {
    for p in ps {
        for mask in 0..64u32 {
            let s: Vec<i64> = (0..6).map(|i| if mask >> i & 1 == 1 { -1 } else { 1 }).collect();
            let b: Vec<Vec<i64>> = bp.iter().map(|r| (0..6).map(|i| s[i] * r[p[i]]).collect()).collect();
            // pick two columns with invertible minor
            for a in 0..6 { for c in a + 1..6 {
                let d = b[0][a] * b[1][c] - b[0][c] * b[1][a];
                if d == 0 { continue; }
                // U = T_cols * adj(B_cols) / d
                let adj = [[b[1][c], -b[0][c]], [-b[1][a], b[0][a]]];
                let mut u = [[0i64; 2]; 2];
                let mut ok = true;
                for r in 0..2 { for k in 0..2 {
                    let num = t[r][a] * adj[0][k] + t[r][c] * adj[1][k];
                    if num % d != 0 { ok = false; } else { u[r][k] = num / d; }
                } }
                if !ok { break; }
                let du = u[0][0] * u[1][1] - u[0][1] * u[1][0];
                if du * du != 1 { break; }
                if (0..2).all(|r| (0..6).all(|i| u[r][0] * b[0][i] + u[r][1] * b[1][i] == t[r][i])) { return Some((p.clone(), s, u)); }
                break;
            } }
        }
    }
    None
}
fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let ps = perms(6);
    let targets: Vec<(&str, Vec<Vec<i64>>)> = vec![
        ("UA", vec![vec![1, 2, 3, 4, 5, 0], vec![0, 0, 0, 0, 0, 1]]),
        ("UB", vec![vec![1, 3, 4, 5, 9, 0], vec![0, 0, 0, 0, 0, 1]]),
        ("UC", vec![vec![1, 0, 1, 2, 3, 3], vec![0, 1, 1, 1, 1, 2]]),
    ];
    let mut files: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.file_name().unwrap().to_str().unwrap().starts_with('R')).collect();
    files.sort();
    let (mut tot, mut bad) = (0, 0);
    let mut cnt = std::collections::BTreeMap::new();
    for f in files {
        let text = std::fs::read_to_string(&f).unwrap();
        if !text.contains(" CRIT ") { continue; }
        let mut brep: Vec<Vec<i64>> = Vec::new();
        let mut bnode: Vec<Vec<i64>> = Vec::new();
        let mut cnode = String::new();
        for line in text.lines() {
            let t: Vec<&str> = line.split_whitespace().collect();
            if t.is_empty() { continue; }
            if t[0] == "REP" { brep = pm(t[6]); }
            if t[0] == "C" && t[2] == "NODE" { bnode = comb(&pm(t[4]), &brep); cnode = t[1].to_string(); }
            if t[0] == "D" && t[2] == "CRIT" {
                tot += 1;
                let bp = comb(&pm(t[4]), &bnode);
                let mut hit = None;
                for (nm, tg) in targets.iter() { if let Some(w) = find(&bp, tg, &ps) { hit = Some((*nm, w)); break; } }
                match hit {
                    Some((nm, (p, s, u))) => {
                        *cnt.entry(nm).or_insert(0) += 1;
                        println!("CRIT {} node {} leaf {} bp {:?} -> {} perm {:?} sign {:?} U {:?}", f.file_name().unwrap().to_str().unwrap(), cnode, t[1], bp, nm, p, s, u);
                    }
                    None => { bad += 1; println!("CRIT {} node {} leaf {} bp {:?} -> NONE", f.file_name().unwrap().to_str().unwrap(), cnode, t[1], bp); }
                }
            }
        }
    }
    println!("TOTAL crit {} identified {:?} unidentified {}", tot, cnt, bad);
}
