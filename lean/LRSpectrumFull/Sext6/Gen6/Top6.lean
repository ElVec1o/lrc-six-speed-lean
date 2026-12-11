import LRSpectrumFull.Sext6.Gen6.Check6

/-!
# Gen6: kernel checker for the top of the flag tree (depth 0 → 2), n = 6 (lane C port of Gen5/Top.lean, 2026-12-10)

Certificate `gen6_top.txt` (generator `ygb_exact` with `YGB_TOP`). Core Lean only.

* `h1Cands` : every nonneg nonincreasing primitive `h ∈ ℤ⁶` with ≥ 2 nonzero entries and
  `3888 |h|² < 84348` (root bound `N (n-2)² 3^{n-1} < 3 (4^{n-1} - 3^{n-1}) n²`).
* each candidate is killed by the root ball (S), or is `e_j + e_l` (then `v_j = -v_l`, non-admissible),
  or is a depth-1 `TNode`.
* `TNode`: basis `b` (5×6) of `h₁^⊥` with right inverse `X`, `e` with `h₁·e = 1`, `D = det(b bᵀ)`,
  `adj` with `G adj = D I`, weights, balls, box. The classes `c ∈ ℤ⁵` of the box that are normalized,
  primitive, inside the ellipsoid, pass (R), R+ and (S) for every ball are exactly the listed children.
* each child carries `h₂` with `b h₂ = c` and a witness `(σ, s, ε, a)`:
  `sᵢ h₁(σ i) = R.h1 i`, `sᵢ h₂(σ i) = ε R.h2 i + a R.h1 i` for the listed rep `R`.
-/

namespace Gen6.Top

open Gen6

structure TBall where
  t : List Int
  r : Int

structure TChild where
  c : List Int
  h2 : List Int
  ri : Nat
  perm : List Nat
  sg : List Int
  eps : Int
  a : Int

structure TNode where
  h1 : List Int
  b : List (List Int)
  e : List Int
  X : List (List Int)
  D : Int
  adj : List (List Int)
  wn : List Int
  balls : List Ball
  box : List Nat
  /-- fast record (checked: `mkNF lvlTop`) -/
  fast : NF
  /-- children grouped by first coordinate `x ∈ [-B₀, B₀]` -/
  groups : List (List TChild)

def TNode.children (T : TNode) : List TChild := T.groups.flatten

inductive Fate where
  | sroot : List Int → Fate
  | nadm : List Int → Fate
  | node : TNode → Fate

/-! ## depth 0 -/

def sqn (h : List Int) : Int := dot h h

/-- root bound -/
def rootB (h : List Int) : Bool := decide (3888 * sqn h < 84348)

def nonincL : List Int → Bool
  | a :: b :: rest => decide (b ≤ a) && nonincL (b :: rest)
  | _ => true

/-- all candidates, lexicographically increasing as the generator emits them -/
def h1Cands : List (List Int) :=
  let r := (List.range 5).map (fun (i : Nat) => (i : Int))
  (r.flatMap fun a => r.flatMap fun b => r.flatMap fun c => r.flatMap fun d => r.flatMap fun e => r.map fun f => [a, b, c, d, e, f]).filter
    fun h => nonincL h && rootB h && gcdL h == 1 && decide (2 ≤ (h.filter (· != 0)).length)

/-- root (S): ball centre (1/2,…,1/2), ρ² = 16/144, t = 4: `(16 N 2^60 - 144 u²)·81 < 144·2^60·175` -/
def rootS (h : List Int) : Bool :=
  forceI ((dist (dot h (List.replicate 6 (P40 / 2))) P40 + 1023) / 1024) fun u =>
    decide ((16 * sqn h * P60 - 144 * u * u) * 81 < 144 * P60 * 175)

def fateH1 : Fate → List Int
  | .sroot h => h
  | .nadm h => h
  | .node T => T.h1

/-- basis rows of `h^⊥` with an integer right inverse -/
def perpOK (h : List Int) (b X : List (List Int)) : Bool :=
  h.length == 6 && b.length == 5 && b.all (fun r => r.length == 6 && dot r h == 0) && rightInvOK b X 5

/-! ## depth 1 -/

/-- ellipsoid for children of a depth-1 node: `m < C₄/(4ρ²)`, `C₄ = 525/81` -/
def inEll1 (D r N : Int) : Bool := decide (4 * r * r * N * 81 < 525 * D * P60)

/-- (S) at depth 1 (t = 3): `(r² N - u² D)·27 < D 2^60 · 37` -/
def sSurv1 (D N : Int) (c : List Int) (bl : Ball) : Bool :=
  forceI ((dist (dot c bl.t) P40 + 1023) / 1024) fun u =>
    decide ((bl.r * bl.r * N - u * u * D) * 27 < D * P60 * 37)

def quadL (A : List (List Int)) (c : List Int) : Int := dot c (matVec A c)

def keep1 (T : TNode) (r : Int) (ab c : List Int) : Bool :=
  normalized c && gcdL c == 1 &&
  forceI (quadL T.adj c) fun N =>
    inEll1 T.D r N && oldR T.D 1 N && rplus T.D 1 N ab c && T.balls.all (sSurv1 T.D N c)

def boxPts : List Nat → List (List Int)
  | [] => [[]]
  | B :: Bs => (rangeZ B).flatMap fun x => (boxPts Bs).map fun v => x :: v

def surv1 (T : TNode) (r : Int) (ab : List Int) : List (List Int) :=
  (boxPts T.box).filter (keep1 T r ab)

/-- depth-1 level: ellipsoid `C₄ = 525/81`, (S) `t = 3` (`37`, `27`); S+ unused. -/
def lvlTop : Lvl := ⟨525, 81, 37, 27, 0, 1⟩

/-- first nonzero entry positive, on pairs -/
def normP : List (Nat × Nat) → Bool
  | [] => false
  | x :: xs => if x.1 = 0 ∧ x.2 = 0 then normP xs else decide (0 < x.1)

def boxPtsP : List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | B :: Bs => (rangeZP B).flatMap fun x => (boxPtsP Bs).map fun v => x :: v

/-- fast depth-1 test: normalised, then `keepF` (gcd, ellipsoid, (R) and R+ with `Dm = 1`, (S); no U) -/
def keepT (T : TNode) (c : List (Nat × Nat)) : Bool := normP c && keepF [] [] T.fast c

/-- box contains the ellipsoid: `525 g_ii 2^60 < (B_i+1)² 4 r² 81` -/
def box1OK (T : TNode) (G : List (List Int)) (r : Int) : Bool :=
  T.box.length == 5 &&
  (List.range 5).all fun i =>
    forceI ((T.box.getD i 0 : Int) + 1) fun B1 =>
      decide (525 * (G.getD i []).getD i 0 * P60 < B1 * B1 * 4 * r * r * 81)

def act (perm : List Nat) (sg h : List Int) : List Int :=
  (List.range 6).map fun i => sg.getD i 0 * h.getD (perm.getD i 0) 0

def permOK (perm : List Nat) (sg : List Int) : Bool :=
  perm.length == 6 && perm.all (· < 6) && perm.Nodup && sg.length == 6 && sg.all (fun s => s * s == 1)

def childOK1 (repH : List (List Int × List Int)) (h1 : List Int) (b : List (List Int)) (ch : TChild) : Bool :=
  ch.h2.length == 6 && matVec b ch.h2 == ch.c && permOK ch.perm ch.sg && ch.eps * ch.eps == 1 &&
  (match repH[ch.ri]? with
   | none => false
   | some (r1, r2) =>
     act ch.perm ch.sg h1 == r1 &&
     act ch.perm ch.sg ch.h2 == (List.range 6).map fun i => ch.eps * r2.getD i 0 + ch.a * r1.getD i 0)

def nodeCore (T : TNode) : Bool :=
  perpOK T.h1 T.b T.X && T.e.length == 6 && dot T.e T.h1 == 1 &&
  T.D * dot T.e T.e - quadL T.adj (matVec T.b T.e) == 1 &&
  (let G := gram T.b
   T.D == detL 5 G && decide (0 < T.D) && adjOKL 5 G T.adj T.D &&
   T.wn == (List.range 6).map (fun j => quadL T.adj (col T.b j)) &&
   T.balls.all (ballOK T.b T.D T.wn) && decide (0 < rmaxOf T.balls) &&
   forceI (rmaxOf T.balls) fun r => box1OK T G r &&
     mkNF lvlTop T.adj (matVec T.adj (matVec T.b T.e)) T.D 1 r T.balls T.b [] == T.fast)

/-- all classes of the box `Bs` behind the prefix `pre` (line-wise) -/
def fullRest (F : NF) (pre : List (Nat × Nat)) : List Nat → List (List Int)
  | [] => []
  | [Bw] => lineSurv F pre (rangeZP Bw)
  | B :: Bs => (rangeZP B).flatMap fun v => fullRest F (pre ++ [v]) Bs

/-- normalised classes (first nonzero entry of the rest positive) behind an all-zero prefix -/
def normRest (F : NF) (pre : List (Nat × Nat)) : List Nat → List (List Int)
  | [] => []
  | [Bw] => lineSurv F pre (rangePP Bw)
  | B :: Bs => normRest F (pre ++ [(0, 0)]) Bs ++ (rangePP B).flatMap fun v => fullRest F (pre ++ [v]) Bs

/-- survivors with first coordinate `x` (pair); empty for `x < 0` (normalisation) -/
def survSlice (T : TNode) (x : Nat × Nat) : List (List Int) :=
  if 0 < x.2 then [] else if x.1 = 0 then normRest T.fast [(0, 0)] T.box.tail else fullRest T.fast [x] T.box.tail

/-- row `(x, y)` of the depth-1 enumeration (`x ≥ 0`; for `x = 0` only `y ≥ 0`) -/
def survRow (T : TNode) (x y : Nat × Nat) : List (List Int) :=
  if x.1 = 0 ∧ y.1 = 0 ∧ y.2 = 0 then normRest T.fast [(0, 0), (0, 0)] T.box.tail.tail
  else fullRest T.fast [x, y] T.box.tail.tail

def rowOK (T : TNode) (x y : Nat × Nat) (g : List TChild) : Bool :=
  survRow T x y == (g.map (·.c)).filter fun c => (c.drop 1).headD 0 == toI y

def sliceOK (T : TNode) (x : Nat × Nat) (g : List TChild) : Bool :=
  survSlice T x == g.map (·.c)

def survOK (T : TNode) : Bool :=
  T.groups.length == (rangeZ (T.box.headD 0)).length &&
  ((rangeZP (T.box.headD 0)).zip T.groups).all fun p => sliceOK T p.1 p.2

def nodeOK (repH : List (List Int × List Int)) (T : TNode) : Bool :=
  nodeCore T && survOK T && T.children.all (childOK1 repH T.h1 T.b)

def fateOK (repH : List (List Int × List Int)) : Fate → Bool
  | .sroot h => !rootS h
  | .nadm h => rootS h && h.filter (· != 0) == [1, 1]
  | .node T => rootS T.h1 && nodeOK repH T

theorem fateOK_node (repH : List (List Int × List Int)) (T : TNode) (h1 : (rootS T.h1 && nodeCore T) = true)
    (hs : survOK T = true) (h2 : T.children.all (childOK1 repH T.h1 T.b) = true) :
    fateOK repH (.node T) = true := by
  simp only [fateOK, nodeOK, Bool.and_eq_true] at *
  exact ⟨h1.1, ⟨h1.2, hs⟩, h2⟩

def checkTopTree (repH : List (List Int × List Int)) (fs : List Fate) : Bool :=
  fs.map fateH1 == h1Cands && fs.all (fateOK repH)

end Gen6.Top
