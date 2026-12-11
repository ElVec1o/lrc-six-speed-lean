import LRSpectrumFull.Sext6.Gen5.Check

/-!
# Gen5: kernel checker for the top of the flag tree (depth 0 → 2), n = 5 (2026-12-10)

Certificate `gen5_top.txt` (generator `ygb_exact` with `YGB_TOP`). Core Lean only.

* `h1Cands` : every nonneg nonincreasing primitive `h ∈ ℤ⁵` with ≥ 2 nonzero entries and
  `729 |h|² < 13125` (root bound `N (n-2)² 3^{n-1} < 3 (4^{n-1} - 3^{n-1}) n²`).
* each candidate is killed by the root ball (S), or is `(1,1,0,0,0)` (then `v₀ = -v₁`, non-admissible),
  or is a depth-1 `TNode`.
* `TNode`: basis `b` (4×5) of `h₁^⊥` with right inverse `X`, `e` with `h₁·e = 1`, `D = det(b bᵀ)`,
  `adj` with `G adj = D I`, weights, balls, box. The classes `c ∈ ℤ⁴` of the box that are normalized,
  primitive, inside the ellipsoid, pass (R), R+ and (S) for every ball are exactly the listed children.
* each child carries `h₂` with `b h₂ = c` and a witness `(σ, s, ε, a)`:
  `sᵢ h₁(σ i) = R.h1 i`, `sᵢ h₂(σ i) = ε R.h2 i + a R.h1 i` for the listed rep `R`.
-/

namespace Gen5.Top

open Gen5

/-- list determinant, Laplace along the first row -/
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
def rootB (h : List Int) : Bool := decide (729 * sqn h < 13125)

def nonincL : List Int → Bool
  | a :: b :: rest => decide (b ≤ a) && nonincL (b :: rest)
  | _ => true

/-- all candidates, lexicographically increasing as the generator emits them -/
def h1Cands : List (List Int) :=
  let r := (List.range 9).map (fun (i : Nat) => (i : Int))
  (r.flatMap fun a => r.flatMap fun b => r.flatMap fun c => r.flatMap fun d => r.map fun e => [a, b, c, d, e]).filter
    fun h => nonincL h && rootB h && gcdL h == 1 && decide (2 ≤ (h.filter (· != 0)).length)

/-- root (S): ball centre (1/2,…,1/2), ρ² = 9/100, t = 3: `(9 N 2^60 - 100 u²)·27 < 100·2^60·37` -/
def rootS (h : List Int) : Bool :=
  forceI ((dist (dot h (List.replicate 5 (P40 / 2))) P40 + 1023) / 1024) fun u =>
    decide ((9 * sqn h * P60 - 100 * u * u) * 27 < 100 * P60 * 37)

def fateH1 : Fate → List Int
  | .sroot h => h
  | .nadm h => h
  | .node T => T.h1

/-- basis rows of `h^⊥` with an integer right inverse -/
def perpOK (h : List Int) (b X : List (List Int)) : Bool :=
  h.length == 5 && b.length == 4 && b.all (fun r => r.length == 5 && dot r h == 0) && rightInvOK b X 4

/-! ## depth 1 -/

/-- ellipsoid for children of a depth-1 node: `m < C₃/(4ρ²)`, `C₃ = 37/9` -/
def inEll1 (D r N : Int) : Bool := decide (4 * r * r * N * 9 < 37 * D * P60)

/-- (S) at depth 1 (t = 2): `(r² N - u² D)·9 < D 2^60 · 7` -/
def sSurv1 (D N : Int) (c : List Int) (bl : Ball) : Bool :=
  forceI ((dist (dot c bl.t) P40 + 1023) / 1024) fun u =>
    decide ((bl.r * bl.r * N - u * u * D) * 9 < D * P60 * 7)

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

/-- box contains the ellipsoid: `37 g_ii 2^60 < (B_i+1)² 4 r² 9` -/
def box1OK (T : TNode) (G : List (List Int)) (r : Int) : Bool :=
  T.box.length == 4 &&
  (List.range 4).all fun i =>
    forceI ((T.box.getD i 0 : Int) + 1) fun B1 =>
      decide (37 * (G.getD i []).getD i 0 * P60 < B1 * B1 * 4 * r * r * 9)

def act (perm : List Nat) (sg h : List Int) : List Int :=
  (List.range 5).map fun i => sg.getD i 0 * h.getD (perm.getD i 0) 0

def permOK (perm : List Nat) (sg : List Int) : Bool :=
  perm.length == 5 && perm.all (· < 5) && perm.Nodup && sg.length == 5 && sg.all (fun s => s * s == 1)

def childOK1 (repH : List (List Int × List Int)) (h1 : List Int) (b : List (List Int)) (ch : TChild) : Bool :=
  ch.h2.length == 5 && matVec b ch.h2 == ch.c && permOK ch.perm ch.sg && ch.eps * ch.eps == 1 &&
  (match repH[ch.ri]? with
   | none => false
   | some (r1, r2) =>
     act ch.perm ch.sg h1 == r1 &&
     act ch.perm ch.sg ch.h2 == (List.range 5).map fun i => ch.eps * r2.getD i 0 + ch.a * r1.getD i 0)

def nodeCore (T : TNode) : Bool :=
  perpOK T.h1 T.b T.X && T.e.length == 5 && dot T.e T.h1 == 1 &&
  T.D * dot T.e T.e - quadL T.adj (matVec T.b T.e) == 1 &&
  (let G := gram T.b
   T.D == detL 4 G && decide (0 < T.D) && adjOKL 4 G T.adj T.D &&
   T.wn == (List.range 5).map (fun j => quadL T.adj (col T.b j)) &&
   T.balls.all (ballOK T.b T.D T.wn) && decide (0 < rmaxOf T.balls) &&
   forceI (rmaxOf T.balls) fun r => box1OK T G r)

/-- survivors with first coordinate `x` -/
def survSlice (T : TNode) (r : Int) (ab : List Int) (x : Int) : List (List Int) :=
  ((boxPts T.box.tail).map fun v => x :: v).filter (keep1 T r ab)

def sliceOK (T : TNode) (x : Int) (g : List TChild) : Bool :=
  forceI (rmaxOf T.balls) fun r =>
    survSlice T r (matVec T.adj (matVec T.b T.e)) x == g.map (·.c)

def survOK (T : TNode) : Bool :=
  T.groups.length == (rangeZ (T.box.headD 0)).length &&
  ((rangeZ (T.box.headD 0)).zip T.groups).all fun p => sliceOK T p.1 p.2

def nodeOK (repH : List (List Int × List Int)) (T : TNode) : Bool :=
  nodeCore T && survOK T && T.children.all (childOK1 repH T.h1 T.b)

def fateOK (repH : List (List Int × List Int)) : Fate → Bool
  | .sroot h => !rootS h
  | .nadm h => rootS h && h == [1, 1, 0, 0, 0]
  | .node T => rootS T.h1 && nodeOK repH T

theorem fateOK_node (repH : List (List Int × List Int)) (T : TNode) (h1 : (rootS T.h1 && nodeCore T) = true)
    (hs : survOK T = true) (h2 : T.children.all (childOK1 repH T.h1 T.b) = true) :
    fateOK repH (.node T) = true := by
  simp only [fateOK, nodeOK, Bool.and_eq_true] at *
  exact ⟨h1.1, ⟨h1.2, hs⟩, h2⟩

def checkTopTree (repH : List (List Int × List Int)) (fs : List Fate) : Bool :=
  fs.map fateH1 == h1Cands && fs.all (fateOK repH)

end Gen5.Top
