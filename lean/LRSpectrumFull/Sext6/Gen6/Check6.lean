/-!
# Gen6: kernel checker for the six-speed YGB flag-tree certificate (lane C, 2026-12-10)

Port of `Sext6/Gen5/Check.lean` (copied and adapted, Gen5 untouched) to `n = 6`. Core Lean only.

Tree levels at `n = 6` (`m` = rank of the free lattice, `k` = depth):
* depth-2 representative `Rep6` (`m = 4`): ellipsoid `C₃ = 37/9`, (S) with `t = 2`, S+ with `C₂ = 7/3`;
  its children (classes `c ∈ ℤ⁴`) are DEAD (S+ point), NADM, or depth-3 nodes;
* depth-3 node `Node3` (`m = 3`): ellipsoid `C₂ = 7/3`, (S) with `t = 1`, S+ with `C₁ = 1`; the Gen5
  rep constants, with `n = 6`; children DEAD / CRIT / NADM / leaf;
* leaf (`m = 2`): ellipsoid `C₁ = 1`, polygon, lines with time witness / zero-duplicate / found (`1/6`).

Every derived datum (Gram, adjugate, determinant, `adj β`, weights, fast-path record) is listed in the
certificate and re-verified here. Nothing is trusted. Soundness (meaning of the tests) is NOT proved here.
-/

namespace Gen6

def force {α : Sort _} (x : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (k 0) (fun m => k (Nat.succ m))

def forceI {α : Sort _} (x : Int) (k : Int → α) : α :=
  Int.casesOn (motive := fun _ => α) x (fun n => force n fun m => k (Int.ofNat m))
    (fun n => force n fun m => k (Int.negSucc m))

theorem force_eq {α : Sort _} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

theorem forceI_eq {α : Sort _} (x : Int) (k : Int → α) : forceI x k = k x := by
  cases x <;> simp [forceI, force_eq]

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def P40 : Int := 1099511627776
def P60 : Int := 1152921504606846976
def P20 : Int := 1048576

def dist (x m : Int) : Int := min (x % m) (m - x % m)

def rangeZ (B : Nat) : List Int := (List.range (2 * B + 1)).map (fun (i : Nat) => (i : Int) - (B : Int))

structure Ball where
  t : List Int
  r : Int

inductive Res
  | W (a q : Int)
  | Z
  | F

structure Line where
  c1 : Int
  c2 : Int
  res : Res

def col (b : List (List Int)) (j : Nat) : List Int := b.map (fun r => r.getD j 0)
def matVec (a : List (List Int)) (v : List Int) : List Int := a.map (fun r => dot r v)
def vecMat (v : List Int) (a : List (List Int)) : List Int :=
  (List.range ((a.headD []).length)).map (fun j => dot v (col a j))
def gram (b : List (List Int)) : List (List Int) := b.map (fun r => b.map (fun s => dot r s))
def flat (m : List (List Int)) : List Int := m.foldr (· ++ ·) []
def rows3 (l : List Int) : List (List Int) := [l.take 3, (l.drop 3).take 3, (l.drop 6).take 3]

def det3 (m : List Int) : Int :=
  match m with
  | [a, b, c, d, e, f, g, h, i] => a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
  | _ => 0

def adj3 (m : List Int) : List Int :=
  match m with
  | [a, b, c, d, e, f, g, h, i] =>
    [e * i - f * h, -(b * i - c * h), b * f - c * e,
     -(d * i - f * g), a * i - c * g, -(a * f - c * d),
     d * h - e * g, -(a * h - b * g), a * e - b * d]
  | _ => []

/-- list determinant, Laplace along the first row (same as `Gen5.Top.detL`) -/
def detL : Nat → List (List Int) → Int
  | 0, _ => 1
  | k + 1, rows =>
    ((List.range (k + 1)).map fun j =>
      (if j % 2 = 0 then 1 else -1) * (rows.headD []).getD j 0 *
        detL k ((rows.drop 1).map fun r => r.eraseIdx j)).sum

/-- `G A = d I` (row lists, size `m`) -/
def adjOKL (m : Nat) (G A : List (List Int)) (d : Int) : Bool :=
  G.length == m && A.length == m && A.all (fun r => r.length == m) &&
  (List.range m).all fun i => (List.range m).all fun j =>
    dot (G.getD i []) (col A j) == if i = j then d else 0

/-- `b X = I_r`, `X` is `6 × r` -/
def rightInvOK (b X : List (List Int)) (r : Nat) : Bool :=
  X.length == 6 && X.all (fun row => row.length == r) &&
  (List.range r).all fun i => (List.range r).all fun j =>
    dot (b.getD i []) (X.map fun row => row.getD j 0) == if i = j then 1 else 0

def quad (a : List Int) (c : List Int) : Int :=
  dot c (matVec ((List.range c.length).map (fun i => (a.drop (i * c.length)).take c.length)) c)

def quadL (A : List (List Int)) (c : List Int) : Int := dot c (matVec A c)

def unitVec (n j : Nat) : List Int := (List.range n).map (fun x => if x = j then 1 else 0)

def gcdL (l : List Int) : Nat := l.foldl (fun g x => Nat.gcd g x.natAbs) 0

/-- ball validity at `n = 6`: `r ≥ 0`, `t ≥ 0`, and for all `j`: `a_j = 6 dist(t·b_j, 2^40) - 2^40 > 0`,
`r² 36 2^20 wn_j ≤ a_j² D`. -/
def ballOK (b : List (List Int)) (D : Int) (wn : List Int) (bl : Ball) : Bool :=
  decide (0 ≤ bl.r) && bl.t.length == b.length && bl.t.all (fun x => decide (0 ≤ x)) &&
  (List.range 6).all (fun j =>
    forceI (6 * dist (dot bl.t (col b j)) P40 - P40) fun a =>
      decide (0 < a) && decide (bl.r * bl.r * 36 * P20 * wn.getD j 0 ≤ a * a * D))

def rmaxOf (bs : List Ball) : Int := bs.foldl (fun m bl => max m bl.r) 0

def normalized : List Int → Bool
  | [] => false
  | x :: xs => if x = 0 then normalized xs else decide (0 < x)

def oldR (D Dm N : Int) : Bool := decide (3 * D * D ≤ 4 * N * Dm)

def rplus (D Dm N : Int) (ab c : List Int) : Bool :=
  forceI (dist (dot c ab) D) fun a => decide (D * D ≤ N * Dm + a * a)

def signFirst : List Int → Int
  | [] => 0
  | x :: xs => if x = 0 then signFirst xs else (if 0 < x then 1 else -1)

def nonincAbs : List Int → Bool
  | a :: b :: rest => decide (b.natAbs ≤ a.natAbs) && nonincAbs (b :: rest)
  | _ => true

def uKeep (b : List (List Int)) (J : List (Nat × List Int)) (c : List Int) : Bool :=
  match J with
  | [] => true
  | _ =>
    let hs := J.map (fun p => dot p.2 c)
    let red := (List.range c.length).map (fun i =>
      c.getD i 0 - dot hs (J.map (fun p => (b.getD i []).getD p.1 0)))
    let sg := signFirst red
    (if sg = 0 then (hs.all (fun x => decide (0 ≤ x)) || hs.all (fun x => decide (x ≤ 0)))
     else hs.all (fun x => decide (0 ≤ sg * x))) && nonincAbs hs

/-! ## fast path on pairs of naturals -/

def pos (x : Int) : Nat := x.toNat
def neg (x : Int) : Nat := (-x).toNat
def rangeZP (B : Nat) : List (Nat × Nat) := (List.range (2 * B + 1)).map fun i => (i - B, B - i)
def rangePP (B : Nat) : List (Nat × Nat) := (List.range B).map fun i => (i + 1, 0)
def toI (x : Nat × Nat) : Int := Int.subNatNat x.1 x.2

def term {α : Sort _} (ap an up un vp vn : Nat) (k : Nat → Nat → α) : α :=
  force (Nat.add (Nat.mul ap up) (Nat.mul an un)) fun sp =>
  force (Nat.add (Nat.mul ap un) (Nat.mul an up)) fun sn =>
  force (Nat.add (Nat.mul sp vp) (Nat.mul sn vn)) fun tp =>
  force (Nat.add (Nat.mul sp vn) (Nat.mul sn vp)) fun tn => k tp tn

def distP (p n M : Nat) : Nat :=
  force (Nat.mod (Nat.add p (Nat.mul n (Nat.sub M 1))) M) fun sm => Nat.min sm (Nat.sub M sm)

/-- signed dot product of a class (pairs) with a coefficient vector (pairs), to a continuation -/
def dotP {α : Sort _} : List (Nat × Nat) → List (Nat × Nat) → (Nat → Nat → α) → α
  | x :: xs, b :: bs, k => dotP xs bs fun p n =>
      force (Nat.add p (Nat.add (Nat.mul x.1 b.1) (Nat.mul x.2 b.2))) fun p' =>
      force (Nat.add n (Nat.add (Nat.mul x.1 b.2) (Nat.mul x.2 b.1))) fun n' => k p' n'
  | _, _, k => k 0 0

/-- (S) on the fast path, generic level: ball `(t, s3)` with `s3 = 3^t r²`; survive iff
`s3 N < SD + p3D u²` with `SD = (4^t - 3^t) D 2^60`, `p3D = 3^t D`. -/
def sSurvG (SD p3D N : Nat) (c : List (Nat × Nat)) (bl : List (Nat × Nat) × Nat) : Bool :=
  dotP c bl.1 fun sp sn =>
  force (Nat.div (Nat.add (distP sp sn 1099511627776) 1023) 1024) fun u =>
  Nat.blt (Nat.mul bl.2 N) (Nat.add SD (Nat.mul p3D (Nat.mul u u)))

/-! ## level data (shared by `Rep6` and `Node3`) -/

/-- fast record of an interior node (m = 3 or 4). `adjT` = list of terms `(ap, an, i, j)` for `i ≤ j`
(off-diagonal entries already doubled), `ab` as pairs, `rE = 4 cd r²`, `tell = cn D 2^60` (ellipsoid
`C = cn/cd`), `tr = 3 D²`, `dd = D²`, `SD`, `p3D` and balls for (S). -/
structure NF where
  adjT : List (Nat × Nat × Nat × Nat)
  ab : List (Nat × Nat)
  D : Nat
  Dm : Nat
  rE : Nat
  tell : Nat
  tr : Nat
  dd : Nat
  SD : Nat
  p3D : Nat
  bs : List (List (Nat × Nat) × Nat)
  /-- U data: per free coordinate `j ∈ J`, the vector `y_j` (pairs) -/
  uy : List (List (Nat × Nat))
  /-- U data: per row `i`, per `j ∈ J`, the entry `b_i[j]` (pairs) -/
  ub : List (List (Nat × Nat))
  deriving DecidableEq

/-- `N = cᵀ adj c` on pairs -/
def quadP {α : Sort _} (c : List (Nat × Nat)) : List (Nat × Nat × Nat × Nat) → (Nat → Nat → α) → α
  | [], k => k 0 0
  | t :: ts, k => quadP c ts fun p n =>
      let ci := c.getD t.2.2.1 (0, 0)
      let cj := c.getD t.2.2.2 (0, 0)
      term t.1 t.2.1 ci.1 ci.2 cj.1 cj.2 fun tp tn =>
      force (Nat.add p tp) fun p' => force (Nat.add n tn) fun n' => k p' n'

def gcdP (c : List (Nat × Nat)) : Nat := c.foldl (fun g x => Nat.gcd g (Nat.add x.1 x.2)) 0

/-- the per-class test of an interior node on the fast path: ellipsoid, (R), primitivity, R+, U, (S). -/
def keepF (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (c : List (Nat × Nat)) : Bool :=
  quadP c F.adjT fun Np Nn =>
  Nat.blt Np Nn ||
  (force (Nat.sub Np Nn) fun N =>
    Nat.blt (Nat.mul F.rE N) F.tell && Nat.ble F.tr (Nat.mul (Nat.mul 4 F.Dm) N) &&
    Nat.beq (gcdP c) 1 &&
    (dotP c F.ab fun Ap An => force (distP Ap An F.D) fun a => Nat.ble F.dd (Nat.add (Nat.mul N F.Dm) (Nat.mul a a))) &&
    uKeep b J (c.map toI) &&
    F.bs.all (sSurvG F.SD F.p3D N c))

/-! ### line-wise (Horner) fast path: the last coordinate `w` varies, the prefix `p` is fixed.
`N(p, w) = C + B w + A w²`, `C = pᵀ adj' p`, `B = Σ_{i<last} 2 adj_{i,last} p_i`, `A = adj_{last,last}`. -/

/-- split the adjT terms into prefix part (`C`), cross part (`B`) and the last diagonal (`A`), evaluated at `p`
(pairs); result to a continuation `k Cp Cn Bp Bn Ap An`. -/
def lineQ {α : Sort _} (last : Nat) (p : List (Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → (Nat → Nat → Nat → Nat → Nat → Nat → α) → α
  | [], k => k 0 0 0 0 0 0
  | t :: ts, k => lineQ last p ts fun Cp Cn Bp Bn Ap An =>
      if t.2.2.2 = last then
        if t.2.2.1 = last then
          force (Nat.add Ap t.1) fun Ap' => force (Nat.add An t.2.1) fun An' => k Cp Cn Bp Bn Ap' An'
        else
          let ci := p.getD t.2.2.1 (0, 0)
          force (Nat.add Bp (Nat.add (Nat.mul t.1 ci.1) (Nat.mul t.2.1 ci.2))) fun Bp' =>
          force (Nat.add Bn (Nat.add (Nat.mul t.1 ci.2) (Nat.mul t.2.1 ci.1))) fun Bn' => k Cp Cn Bp' Bn' Ap An
      else
        let ci := p.getD t.2.2.1 (0, 0)
        let cj := p.getD t.2.2.2 (0, 0)
        term t.1 t.2.1 ci.1 ci.2 cj.1 cj.2 fun tp tn =>
        force (Nat.add Cp tp) fun Cp' => force (Nat.add Cn tn) fun Cn' => k Cp' Cn' Bp Bn Ap An

/-- prefix dot product with all but the last coefficient, and the last coefficient -/
def splitDot {α : Sort _} (p : List (Nat × Nat)) (v : List (Nat × Nat)) (k : Nat → Nat → Nat → Nat → α) : α :=
  dotP p v fun sp sn => let l := v.getD p.length (0, 0); k sp sn l.1 l.2

/-- ball bases along the line: `(base⁺, base⁻, t_last, 3^t r²)`, forced -/
def lineBalls {α : Sort _} (p : List (Nat × Nat)) : List (List (Nat × Nat) × Nat) →
    (List (Nat × Nat × Nat × Nat) → α) → α
  | [], k => k []
  | b :: bs, k => lineBalls p bs fun rest =>
      splitDot p b.1 fun sp sn tl _ => force b.2 fun s3 => k ((sp, sn, tl, s3) :: rest)

/-- (S) for one ball along the line -/
def sSurvW (SD p3D N wp wn : Nat) (bl : Nat × Nat × Nat × Nat) : Bool :=
  force (Nat.add bl.1 (Nat.mul bl.2.2.1 wp)) fun sp =>
  force (Nat.add bl.2.1 (Nat.mul bl.2.2.1 wn)) fun sn =>
  force (Nat.div (Nat.add (distP sp sn 1099511627776) 1023) 1024) fun u =>
  Nat.blt (Nat.mul bl.2.2.2 N) (Nat.add SD (Nat.mul p3D (Nat.mul u u)))

/-- signed pair helpers -/
def sAddMul {α : Sort _} (a : Nat × Nat) (c : Nat × Nat) (w : Nat × Nat) (k : Nat → Nat → α) : α :=
  force (Nat.add a.1 (Nat.add (Nat.mul c.1 w.1) (Nat.mul c.2 w.2))) fun p =>
  force (Nat.add a.2 (Nat.add (Nat.mul c.1 w.2) (Nat.mul c.2 w.1))) fun n => k p n

/-- per line U data: for each `j ∈ J`: `(hb_j, yl_j)` with `h_j(w) = hb_j + yl_j w`; for each row `i`:
`(r0_i, r1_i)` with `red_i(w) = r0_i + r1_i w`, `red_i = c_i - Σ_j h_j b_i[j]`. -/
def lineUH {α : Sort _} (p : List (Nat × Nat)) : List (List (Nat × Nat)) →
    (List ((Nat × Nat) × (Nat × Nat)) → α) → α
  | [], k => k []
  | y :: ys, k => lineUH p ys fun rest => splitDot p y fun hp hn lp ln =>
      k (((hp, hn), (lp, ln)) :: rest)

/-- `Σ_j u_j v_j` on pairs to a continuation -/
def sDot {α : Sort _} : List (Nat × Nat) → List (Nat × Nat) → (Nat → Nat → α) → α
  | x :: xs, y :: ys, k => sDot xs ys fun p n =>
      force (Nat.add p (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2))) fun p' =>
      force (Nat.add n (Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1))) fun n' => k p' n'
  | _, _, k => k 0 0

def lineUR {α : Sort _} (p : List (Nat × Nat)) (last : Nat) (hb yl : List (Nat × Nat)) :
    Nat → List (List (Nat × Nat)) → (List ((Nat × Nat) × (Nat × Nat)) → α) → α
  | _, [], k => k []
  | i, row :: rows, k => lineUR p last hb yl (i + 1) rows fun rest =>
      sDot hb row fun sp sn => sDot yl row fun tp tn =>
      let ci := if i = last then ((0 : Nat), (0 : Nat)) else p.getD i (0, 0)
      let di : Nat := if i = last then 1 else 0
      force (Nat.add ci.1 sn) fun r0p => force (Nat.add ci.2 sp) fun r0n =>
      force (Nat.add di tn) fun r1p => force tp fun r1n =>
      k (((r0p, r0n), (r1p, r1n)) :: rest)

def sgnP (p n : Nat) : Int := if Nat.blt n p then 1 else if Nat.blt p n then -1 else 0
def absP (p n : Nat) : Nat := if Nat.ble n p then Nat.sub p n else Nat.sub n p

/-- the U test along the line, on pairs (same meaning as `uKeep` on the class `p ++ [w]`) -/
def uKeepW (hs : List ((Nat × Nat) × (Nat × Nat))) (rs : List ((Nat × Nat) × (Nat × Nat))) (w : Nat × Nat) : Bool :=
  match hs with
  | [] => true
  | _ =>
    let hv := hs.map fun h => sAddMul h.1 h.2 w fun p n => (p, n)
    let sg := (rs.map fun r => sAddMul r.1 r.2 w fun p n => sgnP p n).foldr (fun x acc => if x = 0 then acc else x) 0
    (if sg = 0 then (hv.all (fun x => Nat.ble x.2 x.1) || hv.all (fun x => Nat.ble x.1 x.2))
     else if sg = 1 then hv.all (fun x => Nat.ble x.2 x.1) else hv.all (fun x => Nat.ble x.1 x.2)) &&
    nonincN (hv.map fun x => absP x.1 x.2)
where
  nonincN : List Nat → Bool
    | a :: b :: rest => Nat.ble b a && nonincN (b :: rest)
    | _ => true

/-- per-line constants (all forced naturals / evaluated lists), passed as one constructor application -/
structure LC where
  rE : Nat
  tell : Nat
  tr : Nat
  Dm4 : Nat
  Dm : Nat
  D : Nat
  dd : Nat
  SD : Nat
  p3D : Nat
  Cp : Nat
  Cn : Nat
  Bp : Nat
  Bn : Nat
  Ap : Nat
  An : Nat
  Gp : Nat
  abp : Nat
  abn : Nat
  alp : Nat
  aln : Nat
  bls : List (Nat × Nat × Nat × Nat)
  hs : List ((Nat × Nat) × (Nat × Nat))
  rs : List ((Nat × Nat) × (Nat × Nat))

/-! The per-point test is a chain of small definitions (each `force` continues with a partially applied constant,
so the kernel never instantiates a large continuation body). Same tests and meaning as `keepF`. -/

def kwS (L : LC) (wp wn N : Nat) : Bool := L.bls.all (sSurvW L.SD L.p3D N wp wn) && uKeepW L.hs L.rs (wp, wn)
def kwR4 (L : LC) (wp wn N a : Nat) : Bool := Nat.ble L.dd (Nat.add (Nat.mul N L.Dm) (Nat.mul a a)) && kwS L wp wn N
def kwR3 (L : LC) (wp wn N Ap' An' : Nat) : Bool := force (distP Ap' An' L.D) (kwR4 L wp wn N)
def kwR2 (L : LC) (wp wn N Ap' : Nat) : Bool :=
  force (Nat.add L.abn (Nat.add (Nat.mul L.alp wn) (Nat.mul L.aln wp))) (kwR3 L wp wn N Ap')
def kwR1 (L : LC) (wp wn N : Nat) : Bool :=
  force (Nat.add L.abp (Nat.add (Nat.mul L.alp wp) (Nat.mul L.aln wn))) (kwR2 L wp wn N)
def kwN (L : LC) (wp wn aw N : Nat) : Bool :=
  Nat.blt (Nat.mul L.rE N) L.tell && Nat.ble L.tr (Nat.mul L.Dm4 N) && Nat.beq (Nat.gcd L.Gp aw) 1 && kwR1 L wp wn N
def kwNn (L : LC) (wp wn aw Np Nn : Nat) : Bool := Nat.blt Np Nn || force (Nat.sub Np Nn) (kwN L wp wn aw)
def kwNp (L : LC) (wp wn aw ww Np : Nat) : Bool :=
  force (Nat.add (Nat.add L.Cn (Nat.add (Nat.mul L.Bp wn) (Nat.mul L.Bn wp))) (Nat.mul L.An ww)) (kwNn L wp wn aw Np)
def kwW (L : LC) (wp wn aw ww : Nat) : Bool :=
  force (Nat.add (Nat.add L.Cp (Nat.add (Nat.mul L.Bp wp) (Nat.mul L.Bn wn))) (Nat.mul L.Ap ww)) (kwNp L wp wn aw ww)
def kwA (L : LC) (wp wn aw : Nat) : Bool := force (Nat.mul aw aw) (kwW L wp wn aw)
def kw1 (L : LC) (wp wn : Nat) : Bool := force (Nat.add wp wn) (kwA L wp wn)
def kw0 (L : LC) (wp : Nat) (w : Nat × Nat) : Bool := force w.2 (kw1 L wp)
/-- the per-point test on a line -/
def keepL (L : LC) (w : Nat × Nat) : Bool := force w.1 fun wp => kw0 L wp w

/-- survivors on the line with prefix `p` among `ws`, as integer lists -/
def lineSurv (F : NF) (p : List (Nat × Nat)) (ws : List (Nat × Nat)) : List (List Int) :=
  force F.rE fun rE => force F.tell fun tell => force F.tr fun tr => force (Nat.mul 4 F.Dm) fun Dm4 =>
  force F.Dm fun Dm => force F.D fun D => force F.dd fun dd => force F.SD fun SD => force F.p3D fun p3D =>
  lineQ p.length p F.adjT fun Cp Cn Bp Bn Ap An =>
  force (gcdP p) fun Gp =>
  splitDot p F.ab fun abp abn alp aln =>
  lineBalls p F.bs fun bls =>
  lineUH p F.uy fun hs =>
  lineUR p p.length (hs.map (·.1)) (hs.map (·.2)) 0 F.ub fun rs =>
  lineOut p (ws.filter (keepL ⟨rE, tell, tr, Dm4, Dm, D, dd, SD, p3D, Cp, Cn, Bp, Bn, Ap, An, Gp, abp, abn, alp, aln, bls, hs, rs⟩))
where
  lineOut (p : List (Nat × Nat)) (ws : List (Nat × Nat)) : List (List Int) := ws.map fun w => p.map toI ++ [toI w]

/-- level constants: ellipsoid `cn/cd`, (S) exponent `t` gives `(4^t - 3^t, 3^t)`, S+ `C = sn/sd`. -/
structure Lvl where
  cn : Int
  cd : Int
  sq : Int
  s3 : Int
  pn : Int
  pd : Int

/-- rep level (k = 2, m = 4): ellipsoid C₃ = 111/27, (S) t = 2, S+ C₂ = 21/9 -/
def lvlRep : Lvl := ⟨111, 27, 7, 9, 21, 9⟩
/-- node level (k = 3, m = 3): ellipsoid C₂ = 21/9, (S) t = 1, S+ C₁ = 3/3 -/
def lvlNode : Lvl := ⟨21, 9, 1, 3, 3, 3⟩

def mkAdjT (adj : List (List Int)) (m : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range m).flatMap fun i => ((List.range m).filter (i ≤ ·)).map fun j =>
    let a := (adj.getD i []).getD j 0
    let a2 := if i = j then a else 2 * a
    (pos a2, neg a2, i, j)

def mkNF (L : Lvl) (adj : List (List Int)) (ab : List Int) (D Dm r : Int) (balls : List Ball)
    (b : List (List Int)) (J : List (Nat × List Int)) : NF :=
  ⟨mkAdjT adj ab.length, ab.map (fun x => (pos x, neg x)), D.toNat, Dm.toNat, (4 * L.cd * r * r).toNat,
   (L.cn * D * P60).toNat, (3 * D * D).toNat, (D * D).toNat, (L.sq * D * P60).toNat, (L.s3 * D).toNat,
   balls.map (fun bl => (bl.t.map fun x => (x.toNat, 0), (L.s3 * bl.r * bl.r).toNat)),
   J.map (fun q => q.2.map fun x => (pos x, neg x)),
   b.map (fun row => J.map fun q => let x := row.getD q.1 0; (pos x, neg x))⟩

/-- box bound: `cn g_ii 2^60 < (B_i + 1)² 4 r² cd` -/
def boxOK (L : Lvl) (G : List (List Int)) (B : List Nat) (r : Int) : Bool :=
  B.length == G.length &&
  (List.range B.length).all fun i =>
    forceI ((B.getD i 0 : Int) + 1) fun B1 =>
      decide (L.cn * (G.getD i []).getD i 0 * P60 < B1 * B1 * 4 * r * r * L.cd)

/-- S+ at level `L`: point `τ b / 2^40` with `c·τ ≡ 0`; for all j: `6 d_j ≥ Q` and
`3 sd N² (6 d_j - Q)² ≥ sn 36 Q² (wn_j N - q_j²)`, `q_j = [bᵀ adj c]_j`. -/
def deadOK (L : Lvl) (b adj : List (List Int)) (wn c tau : List Int) (N : Int) : Bool :=
  tau.length == c.length && (dot c tau) % P40 == 0 &&
  (let ac := matVec adj c
   (List.range 6).all fun j =>
    forceI (dist (dot tau (col b j)) P40) fun d =>
    forceI (dot (col b j) ac) fun qj =>
      decide (P40 ≤ 6 * d) &&
      decide (L.pn * 36 * P40 * P40 * (wn.getD j 0 * N - qj * qj) ≤ 3 * L.pd * N * N * (6 * d - P40) * (6 * d - P40)))

/-- non-admissible: a zero column, or two columns equal up to sign -/
def nadmOK (bp : List (List Int)) : Bool :=
  (List.range 6).any (fun j => (col bp j).all (· == 0)) ||
  (List.range 6).any (fun j => (List.range 6).any (fun l =>
    decide (j < l) && (col bp j == col bp l || col bp j == (col bp l).map (fun x => -x))))

/-- `M` (`(m-1) × m`) spans `{y : y·c = 0}`: `M c = 0` and `det(M G Mᵀ) = N`. -/
def mOK (G : List (List Int)) (M : List (List Int)) (c : List Int) (N : Int) : Bool :=
  M.length + 1 == c.length && M.all (fun r => r.length == c.length && dot r c == 0) &&
  detL M.length (M.map fun r => M.map fun s => dot r (matVec G s)) == N

/-! ## leaves (n = 6 version of Gen5) -/

structure LF where
  a11p : Nat
  a11n : Nat
  a12p : Nat
  a12n : Nat
  a22p : Nat
  a22n : Nat
  b0p : Nat
  b0n : Nat
  b1p : Nat
  b1n : Nat
  D : Nat
  Dm : Nat
  r4 : Nat
  tell : Nat
  tr : Nat
  dd : Nat
  q : Nat
  off : Nat
  vs : List (Nat × Nat × Nat × Nat)
  deriving DecidableEq

structure Leaf where
  M : List (List Int)
  y : List Int
  J : List (Nat × List Int)
  ball : Ball
  kap : List Int
  q : Int
  poly : List (Int × Int)
  e1 : Nat
  e2 : Nat
  pp : List Nat
  X : List (List Int)
  fast : LF
  lines : List Line

structure LD where
  bp : List (List Int)
  D : Int
  Dm : Int
  a11 : Int
  a12 : Int
  a22 : Int
  ab : List Int
  wn : List Int

/-- `b` = basis rows of the parent (3 × 6), `Dp` = parent det -/
def leafData (b : List (List Int)) (Dp : Int) (L : Leaf) : LD :=
  let bp := L.M.map (fun r => vecMat r b)
  let g11 := dot (bp.getD 0 []) (bp.getD 0 [])
  let g12 := dot (bp.getD 0 []) (bp.getD 1 [])
  let g22 := dot (bp.getD 1 []) (bp.getD 1 [])
  let ep := vecMat L.y b
  let be := matVec bp ep
  let ab := [g22 * be.getD 0 0 - g12 * be.getD 1 0, -g12 * be.getD 0 0 + g11 * be.getD 1 0]
  ⟨bp, g11 * g22 - g12 * g12, Dp, g22, -g12, g11, ab,
   (List.range 6).map fun j => quad [g22, -g12, -g12, g11] (col bp j)⟩

/-- insertion sort on naturals (ascending) -/
def insN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insN x ys

def sortN : List Nat → List Nat
  | [] => []
  | x :: xs => insN x (sortN xs)

/-- the twelve lines found by the generator (sorted absolute values): the nine sporadic sets and
`(1..6)`, `(1,3,4,5,9,12)`, `(1,3,4,5,9,18)`. -/
def found12 : List (List Nat) :=
  [[1, 2, 3, 4, 5, 6], [1, 2, 3, 5, 8, 18], [1, 2, 5, 6, 7, 8], [1, 3, 4, 5, 7, 24], [1, 3, 4, 5, 9, 12],
   [1, 3, 4, 5, 9, 18], [1, 3, 4, 5, 18, 46], [1, 4, 5, 6, 7, 22], [1, 4, 5, 6, 7, 33], [2, 3, 5, 6, 8, 11],
   [2, 5, 6, 7, 8, 11], [2, 5, 6, 8, 10, 11]]

/-- time witness `a/q`: all `6 dist(v_j a, q) ≥ q`; zero/duplicate entry; or found: the sorted absolute
values are one of `found12`. -/
def resOK (v : List Int) : Res → Bool
  | .W a q => decide (0 < q) && v.all (fun x => decide (q ≤ 6 * dist (x * a) q))
  | .Z => v.any (· == 0) ||
      (List.range 6).any (fun j => (List.range 6).any (fun l =>
        decide (j < l) && (v.getD j 0).natAbs == (v.getD l 0).natAbs))
  | .F => found12.contains (sortN (v.map Int.natAbs))

def lineVec (bp : List (List Int)) (c1 c2 : Int) : List Int :=
  (List.range 6).map fun x => -c2 * (bp.getD 0 []).getD x 0 + c1 * (bp.getD 1 []).getD x 0

/-- polygon vertices alive: `κ_j + 1/6 ≤ β_j·p ≤ κ_j + 5/6`. -/
def polyOK (bp : List (List Int)) (L : Leaf) : Bool :=
  decide (0 < L.q) && L.kap.length == 6 && decide (3 ≤ L.poly.length) &&
  L.poly.all fun p => (List.range 6).all fun j =>
    forceI ((bp.getD 0 []).getD j 0 * p.1 + (bp.getD 1 []).getD j 0 * p.2) fun s =>
      decide (L.q * (6 * L.kap.getD j 0 + 1) ≤ 6 * s) && decide (6 * s ≤ L.q * (6 * L.kap.getD j 0 + 5))

def polyKeepF (q off c1p c1n c2p c2n : Nat) (vs : List (Nat × Nat × Nat × Nat)) : Bool :=
  let w := fun (v : Nat × Nat × Nat × Nat) =>
    (Nat.add (Nat.add (Nat.add (Nat.mul c1p v.1) (Nat.mul c1n v.2.1)) (Nat.add (Nat.mul c2p v.2.2.1) (Nat.mul c2n v.2.2.2))) off,
     Nat.add (Nat.add (Nat.mul c1p v.2.1) (Nat.mul c1n v.1)) (Nat.add (Nat.mul c2p v.2.2.2) (Nat.mul c2n v.2.2.1)))
  match vs with
  | [] => true
  | v0 :: rest =>
    let p0 := w v0
    Nat.blt p0.1 p0.2 ||
    (force (Nat.sub p0.1 p0.2) fun w0 => force (Nat.div w0 q) fun k0 =>
      (rest.any fun v => let p := w v; Nat.blt p.1 p.2) ||
      (Nat.beq (Nat.mod w0 q) 0 == false &&
       rest.all fun v => let p := w v; force (Nat.sub p.1 p.2) fun wv =>
         Nat.beq (Nat.div wv q) k0 && !(Nat.beq (Nat.mod wv q) 0)))

def mkLF (L : Leaf) (d : LD) : LF :=
  let mx := L.poly.foldl (fun m p => max m p.1.natAbs) 0
  let my := L.poly.foldl (fun m p => max m p.2.natAbs) 0
  let q := L.q.toNat
  ⟨pos d.a11, neg d.a11, pos d.a12, neg d.a12, pos d.a22, neg d.a22, pos (d.ab.getD 0 0), neg (d.ab.getD 0 0),
   pos (d.ab.getD 1 0), neg (d.ab.getD 1 0), d.D.toNat, d.Dm.toNat, (4 * L.ball.r * L.ball.r).toNat,
   (d.D * P60).toNat, (3 * d.D * d.D).toNat, (d.D * d.D).toNat, q, q * (1 + (L.e1 * mx + L.e2 * my) / q),
   L.poly.map fun p => (pos p.1, neg p.1, pos p.2, neg p.2)⟩

def keep2F (L : Leaf) (bp : List (List Int)) (F : LF) (c1p c1n c2p c2n : Nat) : Bool :=
  Nat.beq (Nat.gcd (Nat.add c1p c1n) (Nat.add c2p c2n)) 1 &&
  polyKeepF F.q F.off c1p c1n c2p c2n F.vs &&
  (term F.a11p F.a11n c1p c1n c1p c1n fun p0 n0 => term F.a22p F.a22n c2p c2n c2p c2n fun p1 n1 =>
   term F.a12p F.a12n c1p c1n c2p c2n fun p2 n2 =>
   force (Nat.add (Nat.add p0 p1) (Nat.mul 2 p2)) fun Np => force (Nat.add (Nat.add n0 n1) (Nat.mul 2 n2)) fun Nn =>
   Nat.blt Np Nn ||
   (force (Nat.sub Np Nn) fun N =>
     Nat.blt (Nat.mul F.r4 N) F.tell && Nat.ble F.tr (Nat.mul (Nat.mul 4 F.Dm) N) &&
     (force (Nat.add (Nat.add (Nat.mul c1p F.b0p) (Nat.mul c1n F.b0n)) (Nat.add (Nat.mul c2p F.b1p) (Nat.mul c2n F.b1n))) fun Ap =>
      force (Nat.add (Nat.add (Nat.mul c1p F.b0n) (Nat.mul c1n F.b0p)) (Nat.add (Nat.mul c2p F.b1n) (Nat.mul c2n F.b1p))) fun An =>
      force (distP Ap An F.D) fun a => Nat.ble F.dd (Nat.add (Nat.mul N F.Dm) (Nat.mul a a))) &&
     uKeep bp L.J [toI (c1p, c1n), toI (c2p, c2n)]))

def survLeaf (L : Leaf) (d : LD) : List (Int × Int) :=
  let F := L.fast
  let k := fun (x y : Nat × Nat) => keep2F L d.bp F x.1 x.2 y.1 y.2
  (((rangePP L.e2).filter fun y => k (0, 0) y).map fun y => ((0 : Int), toI y)) ++
  ((rangePP L.e1).flatMap fun x => ((rangeZP L.e2).filter fun y => k x y).map fun y => (toI x, toI y))

def leafBoxOK (L : Leaf) (d : LD) : Bool :=
  let p := fun k => L.poly.getD (L.pp.getD k 0) (0, 0)
  let d1 := ((p 0).1 - (p 1).1, (p 0).2 - (p 1).2)
  let d2 := ((p 2).1 - (p 3).1, (p 2).2 - (p 3).2)
  let dt := (d1.1 * d2.2 - d1.2 * d2.1).natAbs
  let e1 : Int := (L.e1 : Int) + 1
  let e2 : Int := (L.e2 : Int) + 1
  (decide (d.a22 * P60 < e1 * e1 * 4 * L.ball.r * L.ball.r) ||
    (decide (0 < dt) && decide (L.q * ((d1.2.natAbs : Int) + d2.2.natAbs) ≤ e1 * dt))) &&
  (decide (d.a11 * P60 < e2 * e2 * 4 * L.ball.r * L.ball.r) ||
    (decide (0 < dt) && decide (L.q * ((d1.1.natAbs : Int) + d2.1.natAbs) ≤ e2 * dt)))

/-! ## depth-3 nodes (m = 3) -/

inductive Kind3
  | dead (tau : List Int)
  | crit (M : List (List Int))
  | nadm (M : List (List Int))
  | leaf (L : Leaf)

structure Child3 where
  c : List Int
  k : Kind3

/-- depth-3 node: `b = M b_rep`, `e = y b_rep`, Gram `g`, adjugate, `D = det g` (= parent `N`),
`Dm` = parent `D`, `ab = adj (b e)`, weights. -/
structure Node3 where
  M : List (List Int)
  y : List Int
  b : List (List Int)
  e : List Int
  g : List Int
  adj : List Int
  D : Int
  ab : List Int
  wn : List Int
  J : List (Nat × List Int)
  balls : List Ball
  B : List Nat
  X : List (List Int)
  fast : NF
  children : List Child3

def leafOK (P : Node3) (c : List Int) (N : Int) (L : Leaf) : Bool :=
  mOK (rows3 P.g) L.M c N && L.y.length == 3 && dot L.y c == 1 &&
  (let d := leafData P.b P.D L
   decide (0 < d.D) && P.D == det3 (flat (gram (d.bp ++ [vecMat L.y P.b]))) && rightInvOK d.bp L.X 2 &&
   L.J.all (fun p => p.2.length == 2 && vecMat p.2 d.bp == unitVec 6 p.1) &&
   ballOK d.bp d.D d.wn L.ball && polyOK d.bp L && leafBoxOK L d &&
   mkLF L d == L.fast && survLeaf L d == L.lines.map (fun l => (l.c1, l.c2)) &&
   L.lines.all (fun l => resOK (lineVec d.bp l.c1 l.c2) l.res))

def child3OK (P : Node3) (ch : Child3) : Bool :=
  ch.c.length == 3 &&
  forceI (quad P.adj ch.c) fun N =>
  match ch.k with
  | .dead tau => deadOK lvlNode P.b (rows3 P.adj) P.wn ch.c tau N
  | .crit M => mOK (rows3 P.g) M ch.c N
  | .nadm M => mOK (rows3 P.g) M ch.c N && nadmOK (M.map (fun r => vecMat r P.b))
  | .leaf L => leafOK P ch.c N L

/-- the normalised classes of a 3-box passing `keepF`, lexicographic -/
def surv3 (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (B : List Nat) : List (List Int) :=
  let L := fun (p : List (Nat × Nat)) (ws : List (Nat × Nat)) => lineSurv F p ws
  L [(0, 0), (0, 0)] (rangePP (B.getD 2 0)) ++
  ((rangePP (B.getD 1 0)).flatMap fun y => L [(0, 0), y] (rangeZP (B.getD 2 0))) ++
  ((rangePP (B.getD 0 0)).flatMap fun x => (rangeZP (B.getD 1 0)).flatMap fun y => L [x, y] (rangeZP (B.getD 2 0)))

/-! ## depth-2 representatives (m = 4) -/

inductive Kind6
  | dead (tau : List Int)
  | nadm (M : List (List Int))
  | node (P : Node3)

structure Child6 where
  c : List Int
  k : Kind6

structure Rep6 where
  h1 : List Int
  h2 : List Int
  b : List (List Int)
  e : List Int
  g : List (List Int)
  adj : List (List Int)
  D : Int
  Dm : Int
  ab : List Int
  wn : List Int
  J : List (Nat × List Int)
  balls : List Ball
  B : List Nat
  X : List (List Int)
  fast : NF

def repDataOK (R : Rep6) : Bool :=
  R.h1.length == 6 && R.h2.length == 6 && R.b.length == 4 && R.b.all (fun r => r.length == 6) &&
  gcdL R.h1 == 1 &&
  R.b.all (fun r => dot r R.h1 == 0 && dot r R.h2 == 0) &&
  dot R.e R.h1 == 0 && dot R.e R.h2 == 1 && R.e.length == 6 &&
  R.g == gram R.b && R.D == detL 4 R.g && decide (0 < R.D) && adjOKL 4 R.g R.adj R.D &&
  R.Dm == dot R.h1 R.h1 && R.Dm == detL 5 (gram (R.b ++ [R.e])) && decide (0 < R.Dm) &&
  rightInvOK R.b R.X 4 &&
  R.ab == matVec R.adj (matVec R.b R.e) &&
  R.wn == (List.range 6).map (fun j => quadL R.adj (col R.b j)) &&
  R.J.all (fun p => decide (p.1 < 6) && vecMat p.2 R.b == unitVec 6 p.1 && p.2.length == 4) &&
  decide ((R.J.map Prod.fst).Nodup) &&
  R.B.length == 4

/-- top data of a rep: data, balls, box, fast record -/
def repTopOK (R : Rep6) : Bool :=
  repDataOK R && R.balls.all (ballOK R.b R.D R.wn) && decide (0 < rmaxOf R.balls) &&
  forceI (rmaxOf R.balls) fun r =>
    boxOK lvlRep R.g R.B r && mkNF lvlRep R.adj R.ab R.D R.Dm r R.balls R.b R.J == R.fast

/-- survivors of the rep box with first coordinate `x` (pairs), lexicographic in `(y, z, w)`. -/
def survSlice (R : Rep6) (x : Nat × Nat) : List (List Int) :=
  let B := R.B
  let L := fun (p : List (Nat × Nat)) (ws : List (Nat × Nat)) => lineSurv R.fast p ws
  if x.1 = 0 ∧ x.2 = 0 then
    L [(0, 0), (0, 0), (0, 0)] (rangePP (B.getD 3 0)) ++
    ((rangePP (B.getD 2 0)).flatMap fun z => L [(0, 0), (0, 0), z] (rangeZP (B.getD 3 0))) ++
    ((rangePP (B.getD 1 0)).flatMap fun y => (rangeZP (B.getD 2 0)).flatMap fun z =>
      L [(0, 0), y, z] (rangeZP (B.getD 3 0)))
  else
    (rangeZP (B.getD 1 0)).flatMap fun y => (rangeZP (B.getD 2 0)).flatMap fun z =>
      L [x, y, z] (rangeZP (B.getD 3 0))

/-- listed classes with first two coordinates `x, y` -/
def kidsXY (cs : List (List Int)) (x y : Int) : List (List Int) :=
  cs.filter fun c => c.headD 0 == x && (c.drop 1).headD 0 == y

/-- survivors of the rep box with prefix `(x, y)` (all `z`, `w`) -/
def survXY (R : Rep6) (x y : Nat × Nat) : List (List Int) :=
  (rangeZP (R.B.getD 2 0)).flatMap fun z => lineSurv R.fast [x, y, z] (rangeZP (R.B.getD 3 0))

/-- survivors with `x = y = 0` (normalised: `z > 0`, or `z = 0, w > 0`) -/
def survX0Y0 (R : Rep6) : List (List Int) :=
  lineSurv R.fast [(0, 0), (0, 0), (0, 0)] (rangePP (R.B.getD 3 0)) ++
  ((rangePP (R.B.getD 2 0)).flatMap fun z => lineSurv R.fast [(0, 0), (0, 0), z] (rangeZP (R.B.getD 3 0)))

/-- row `(x, y)` of the rep enumeration (`x > 0`, or `x = 0` and `y > 0`) -/
def xyOK (R : Rep6) (cs : List (List Int)) (x : Nat) (y : Int) : Bool :=
  survXY R (x, 0) (pos y, neg y) == kidsXY cs x y

def x0y0OK (R : Rep6) (cs : List (List Int)) : Bool := survX0Y0 R == kidsXY cs 0 0

/-- the listed child classes `cs` with first coordinate `x` -/
def kidsAt (cs : List (List Int)) (x : Int) : List (List Int) :=
  cs.filter fun c => c.headD 0 == x

/-- slice `x ∈ [0, B₀]` of the rep enumeration -/
def sliceOK (R : Rep6) (cs : List (List Int)) (x : Nat) : Bool :=
  survSlice R (x, 0) == kidsAt cs (x : Int)

/-- the listed child classes are normalised with first coordinate in `[0, B₀]` -/
def kidsShapeOK (R : Rep6) (cs : List (List Int)) : Bool :=
  cs.all (fun c => c.length == 4 && normalized c && decide (c.headD 0 ≤ (R.B.headD 0 : Int)))

/-- node data of a depth-3 child `c` of `R` with `N = cᵀ adj c` -/
def node3DataOK (R : Rep6) (c : List Int) (N : Int) (P : Node3) : Bool :=
  mOK R.g P.M c N && P.y.length == 4 && dot P.y c == 1 &&
  P.b == P.M.map (fun r => vecMat r R.b) && P.e == vecMat P.y R.b &&
  P.g == flat (gram P.b) && P.adj == adj3 P.g && P.D == det3 P.g && P.D == N && decide (0 < P.D) &&
  R.D == detL 4 (gram (P.b ++ [P.e])) &&
  rightInvOK P.b P.X 3 &&
  P.ab == matVec (rows3 P.adj) (matVec P.b P.e) &&
  P.wn == (List.range 6).map (fun j => quad P.adj (col P.b j)) &&
  P.J.all (fun p => decide (p.1 < 6) && vecMat p.2 P.b == unitVec 6 p.1 && p.2.length == 3) &&
  decide ((P.J.map Prod.fst).Nodup) &&
  P.B.length == 3 &&
  P.balls.all (ballOK P.b P.D P.wn) && decide (0 < rmaxOf P.balls) &&
  forceI (rmaxOf P.balls) fun r =>
    boxOK lvlNode (rows3 P.g) P.B r && mkNF lvlNode (rows3 P.adj) P.ab P.D R.D r P.balls P.b P.J == P.fast

/-- the enumeration of a depth-3 node -/
def node3SurvOK (P : Node3) : Bool := surv3 P.b P.J P.fast P.B == P.children.map (·.c)

def node3OK (R : Rep6) (c : List Int) (N : Int) (P : Node3) : Bool :=
  node3DataOK R c N P && node3SurvOK P && P.children.all (child3OK P)

def child6OK (R : Rep6) (ch : Child6) : Bool :=
  ch.c.length == 4 &&
  forceI (quadL R.adj ch.c) fun N =>
  match ch.k with
  | .dead tau => deadOK lvlRep R.b R.adj R.wn ch.c tau N
  | .nadm M => mOK R.g M ch.c N && nadmOK (M.map (fun r => vecMat r R.b))
  | .node P => node3OK R ch.c N P

/-- the part of `child6OK` that does not descend into the children of a depth-3 node -/
def child6TopOK (R : Rep6) (ch : Child6) : Bool :=
  ch.c.length == 4 &&
  forceI (quadL R.adj ch.c) fun N =>
  match ch.k with
  | .dead tau => deadOK lvlRep R.b R.adj R.wn ch.c tau N
  | .nadm M => mOK R.g M ch.c N && nadmOK (M.map (fun r => vecMat r R.b))
  | .node P => node3DataOK R ch.c N P && node3SurvOK P

/-- children `[a, a+len)` of the depth-3 node at position `i` of `kids` (true for a non-node) -/
def kidLeavesOK (kids : List Child6) (i a len : Nat) : Bool :=
  match kids[i]? with
  | some ⟨_, .node P⟩ => ((P.children.drop a).take len).all (child3OK P)
  | _ => true

/-- split form of `chunkOK`: classes and the top parts of all children -/
def chunkTopOK (R : Rep6) (cs : List (List Int)) (a : Nat) (kids : List Child6) : Bool :=
  kids.map (·.c) == (cs.drop a).take kids.length && kids.all (child6TopOK R)

/-- a chunk of children: classes agree with `cs[a, a+len)`, every child closed -/
def chunkOK (R : Rep6) (cs : List (List Int)) (a : Nat) (kids : List Child6) : Bool :=
  kids.map (·.c) == (cs.drop a).take kids.length && kids.all (child6OK R)

/-- the whole rep, unsharded: header `R`, child classes `cs`, children `kids` -/
def checkRep6 (R : Rep6) (cs : List (List Int)) (kids : List Child6) : Bool :=
  repTopOK R && kidsShapeOK R cs &&
  (List.range (R.B.headD 0 + 1)).all (sliceOK R cs) &&
  kids.length == cs.length && chunkOK R cs 0 kids

end Gen6
