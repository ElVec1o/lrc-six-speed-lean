import LRSpectrumFull.Sext6.Gen6.Check6

/-!
# Gen6 lane C (2026-12-10): fast line path for the real checker (port of Fable/Fast.lean, FABLE_KERNEL 2.2)

Copy of the Fable prototype with one change: the (R) hole is cut only when the line quadratic is positive everywhere
(`b2 < c4`, discriminant test), because `keepL` keeps points with `N < 0`. Exactness: `FastC6Eq.lineSurvF_zero` /
`lineSurvF_pos` (`lineSurvF = lineSurv` on `rangeZP` / `rangePP`), so lanes A/B's soundness of `lineSurv` transfers.
-/

namespace Gen6.FastC
open Gen6

/-- `min a b` with accelerated operations only -/
def minN (a b : Nat) : Nat := Nat.sub a (Nat.sub a b)
def maxN (a b : Nat) : Nat := Nat.add a (Nat.sub b a)

/-- `distP` without `force` / `Nat.min` (same value) -/
def distQ (p n M : Nat) : Nat :=
  minN (Nat.mod (Nat.add p (Nat.mul n (Nat.sub M 1))) M)
       (Nat.sub M (Nat.mod (Nat.add p (Nat.mul n (Nat.sub M 1))) M))

/-- `sSurvW` as one pure expression (same value) -/
def sSurvQ (SD p3D N wp wn : Nat) (bl : Nat × Nat × Nat × Nat) : Bool :=
  Nat.blt (Nat.mul bl.2.2.2 N)
    (Nat.add SD (Nat.mul p3D (Nat.pow (Nat.div (Nat.add (distQ (Nat.add bl.1 (Nat.mul bl.2.2.1 wp))
      (Nat.add bl.2.1 (Nat.mul bl.2.2.1 wn)) 1099511627776) 1023) 1024) 2)))

def keepM (L : LC) (wp wn aw N : Nat) : Bool :=
  Nat.blt (Nat.mul L.rE N) L.tell && Nat.ble L.tr (Nat.mul L.Dm4 N) && Nat.beq (Nat.gcd L.Gp aw) 1 &&
  Nat.ble L.dd (Nat.add (Nat.mul N L.Dm)
    (Nat.pow (distQ (Nat.add L.abp (Nat.add (Nat.mul L.alp wp) (Nat.mul L.aln wn)))
                    (Nat.add L.abn (Nat.add (Nat.mul L.alp wn) (Nat.mul L.aln wp))) L.D) 2)) &&
  L.bls.all (sSurvQ L.SD L.p3D N wp wn) && uKeepW L.hs L.rs (wp, wn)

def keepNN (L : LC) (wp wn aw Np Nn : Nat) : Bool := Nat.blt Np Nn || keepM L wp wn aw (Nat.sub Np Nn)

/-- `keepL` as a pure expression (same value as `keepL L (wp, wn)`) -/
def keepQ (L : LC) (wp wn : Nat) : Bool :=
  keepNN L wp wn (Nat.add wp wn)
    (Nat.add (Nat.add L.Cp (Nat.add (Nat.mul L.Bp wp) (Nat.mul L.Bn wn))) (Nat.mul L.Ap (Nat.pow (Nat.add wp wn) 2)))
    (Nat.add (Nat.add L.Cn (Nat.add (Nat.mul L.Bp wn) (Nat.mul L.Bn wp))) (Nat.mul L.An (Nat.pow (Nat.add wp wn) 2)))

def dotPr (xs bs : List (Nat × Nat)) : Nat × Nat := dotP xs bs fun p n => (p, n)

/-- the per-line record with LAZY fields (only `C, B, A` are forced, by `lineQ`) -/
def mkL (F : NF) (p : List (Nat × Nat)) (Cp Cn Bp Bn Ap An : Nat) : LC :=
  ⟨F.rE, F.tell, F.tr, Nat.mul 4 F.Dm, F.Dm, F.D, F.dd, F.SD, F.p3D, Cp, Cn, Bp, Bn, Ap, An, gcdP p,
   (dotPr p F.ab).1, (dotPr p F.ab).2, (F.ab.getD p.length (0, 0)).1, (F.ab.getD p.length (0, 0)).2,
   F.bs.map (fun b => ((dotPr p b.1).1, (dotPr p b.1).2, (b.1.getD p.length (0, 0)).1, b.2)),
   lineUH p F.uy (fun h => h),
   lineUR p p.length ((lineUH p F.uy (fun h => h)).map (·.1)) ((lineUH p F.uy (fun h => h)).map (·.2)) 0 F.ub (fun r => r)⟩

/-! ### shell cut: candidates from an integer square root (heuristic), certified by evaluation -/

def nw (n x : Nat) : Nat := Nat.div (Nat.add x (Nat.div n x)) 2
/-- Newton from above, six steps: `⌊√n⌋` or `⌊√n⌋ + 1` in the range used (heuristic only) -/
def isq (n : Nat) : Nat :=
  nw n (nw n (nw n (nw n (nw n (nw n (Nat.pow 2 (Nat.add (Nat.div (Nat.log2 n) 2) 1)))))))

/-- line quadratic at the shifted coordinate `z' = z + K`, as a pair -/
def nP (Cp Bp Bn Ap K z : Nat) : Nat :=
  Nat.add (Nat.add Cp (Nat.add (Nat.mul Bp (Nat.sub z K)) (Nat.mul Bn (Nat.sub K z))))
    (Nat.mul Ap (Nat.pow (Nat.add (Nat.sub z K) (Nat.sub K z)) 2))

/-- out of the ellipsoid at `z'` -/
def outP (rE tell Cp Cn Bp Bn Ap An K z : Nat) : Bool :=
  Nat.ble (nP Cn Bn Bp An K z) (nP Cp Bp Bn Ap K z) &&
  Nat.ble tell (Nat.mul rE (Nat.sub (nP Cp Bp Bn Ap K z) (nP Cn Bn Bp An K z)))

/-- in the (R) hole at `z'`: `Dm4 N < tr` -/
def holeP (tr Dm4 Cp Cn Bp Bn Ap An K z : Nat) : Bool :=
  Nat.ble (nP Cn Bn Bp An K z) (nP Cp Bp Bn Ap K z) &&
  Nat.blt (Nat.mul Dm4 (Nat.sub (nP Cp Bp Bn Ap K z) (nP Cn Bn Bp An K z))) tr

/-- slope `2 A z + B ≤ 0` (`dir = false`) or `≥ 0` (`dir = true`) at `z'` -/
def slopeP (dir : Bool) (Bp Bn Ap An K z : Nat) : Bool :=
  bif dir then
    Nat.ble (Nat.add Bn (Nat.add (Nat.mul (Nat.mul 2 Ap) (Nat.sub K z)) (Nat.mul (Nat.mul 2 An) (Nat.sub z K))))
            (Nat.add Bp (Nat.add (Nat.mul (Nat.mul 2 Ap) (Nat.sub z K)) (Nat.mul (Nat.mul 2 An) (Nat.sub K z))))
  else
    Nat.ble (Nat.add Bp (Nat.add (Nat.mul (Nat.mul 2 Ap) (Nat.sub z K)) (Nat.mul (Nat.mul 2 An) (Nat.sub K z))))
            (Nat.add Bn (Nat.add (Nat.mul (Nat.mul 2 Ap) (Nat.sub K z)) (Nat.mul (Nat.mul 2 An) (Nat.sub z K))))

/-- shifted line data `(A2, B'p, B'n, 4AC')`, `A2 = 2A` -/
structure Sh where
  A2 : Nat
  m1 : Nat   -- B'n  (so that 2A z' is compared with m1 - m0 ± s)
  m0 : Nat   -- B'p
  b2 : Nat   -- B'^2
  c4 : Nat   -- 4 A C'

def mkSh (Cp Cn Bp Bn Ap An K : Nat) : Sh :=
  ⟨Nat.mul 2 (Nat.sub Ap An),
   Nat.sub (Nat.add Bn (Nat.mul (Nat.mul 2 (Nat.sub Ap An)) K)) Bp,
   Nat.sub Bp (Nat.add Bn (Nat.mul (Nat.mul 2 (Nat.sub Ap An)) K)),
   Nat.pow (Nat.add (Nat.sub (Nat.add Bn (Nat.mul (Nat.mul 2 (Nat.sub Ap An)) K)) Bp)
                    (Nat.sub Bp (Nat.add Bn (Nat.mul (Nat.mul 2 (Nat.sub Ap An)) K)))) 2,
   Nat.mul (Nat.mul 4 (Nat.sub Ap An))
     (Nat.sub (Nat.add (Nat.add Cp (Nat.mul Bn K)) (Nat.mul (Nat.sub Ap An) (Nat.mul K K))) (Nat.add Cn (Nat.mul Bp K)))⟩

def loC (S : Sh) (s : Nat) : Nat := Nat.div (Nat.add (Nat.sub S.m1 (Nat.add S.m0 s)) (Nat.sub S.A2 1)) S.A2
def hiC (S : Sh) (s : Nat) : Nat := Nat.div (Nat.sub (Nat.add (Nat.add S.m1 s) S.A2) S.m0) S.A2
def clampN (x lo hi : Nat) : Nat := maxN lo (minN x hi)

/-- candidate outer chord `[lo, hi)` in `[a0, nz]` -/
def outerLo (S : Sh) (T a0 nz : Nat) : Nat :=
  clampN (loC S (Nat.add (isq (Nat.sub (Nat.add S.b2 (Nat.mul (Nat.mul 2 S.A2) T)) S.c4)) 1)) a0 nz
def outerHi (S : Sh) (T a0 nz : Nat) : Nat :=
  clampN (hiC S (Nat.add (isq (Nat.sub (Nat.add S.b2 (Nat.mul (Nat.mul 2 S.A2) T)) S.c4)) 1)) a0 nz

/-- certified left end: `lo0 = a0`, or `lo0 - 1` is out, on the falling side, and `A ≥ 0` -/
def cutLo (F : NF) (Cp Cn Bp Bn Ap An K a0 lo0 : Nat) : Nat :=
  bif Nat.beq lo0 a0 || (Nat.ble An Ap && outP F.rE F.tell Cp Cn Bp Bn Ap An K (Nat.sub lo0 1) &&
      slopeP false Bp Bn Ap An K (Nat.sub lo0 1)) then lo0 else a0

/-- certified right end: `hi0 = nz`, or `hi0` is out, on the rising side, and `A ≥ 0` -/
def cutHi (F : NF) (Cp Cn Bp Bn Ap An K nz hi0 : Nat) : Nat :=
  bif Nat.beq hi0 nz || (Nat.ble An Ap && outP F.rE F.tell Cp Cn Bp Bn Ap An K hi0 && slopeP true Bp Bn Ap An K hi0)
    then hi0 else nz

/-- the hole selection with candidate ends `hl, hh` -/
def holeSel (F : NF) (Cp Cn Bp Bn Ap An K : Nat) (S : Sh) (Dm4 lo hi : Nat) (hole : Bool) (hl hh : Nat) :
    Nat × Nat × Nat × Nat :=
  bif hole && Nat.blt S.b2 S.c4 && Nat.blt hl hh && holeP F.tr Dm4 Cp Cn Bp Bn Ap An K hl &&
      holeP F.tr Dm4 Cp Cn Bp Bn Ap An K (Nat.sub hh 1)
  then (lo, hl, hh, hi) else (lo, hi, hi, hi)

/-- certified (R) hole `[hl, hh)` inside `[lo, hi)`: quadratic positive everywhere (`b2 < c4`), both ends in the hole -/
def cutHole (F : NF) (Cp Cn Bp Bn Ap An K : Nat) (S : Sh) (Dm4 lo hi : Nat) : Nat × Nat × Nat × Nat :=
  (fun (sh : Nat) (hole : Bool) =>
    holeSel F Cp Cn Bp Bn Ap An K S Dm4 lo hi hole (clampN (loC S sh) lo hi) (clampN (hiC S sh) lo hi))
   (Nat.sub (isq (Nat.sub (Nat.add S.b2 (Nat.mul (Nat.mul 2 S.A2) (Nat.sub (Nat.div (Nat.add F.tr (Nat.sub Dm4 1)) Dm4) 1))) S.c4)) 1)
   (Nat.blt 0 (Nat.div (Nat.add F.tr (Nat.sub Dm4 1)) Dm4) &&
    Nat.blt S.c4 (Nat.add S.b2 (Nat.mul (Nat.mul 2 S.A2) (Nat.sub (Nat.div (Nat.add F.tr (Nat.sub Dm4 1)) Dm4) 1))))

/-- the four cut points `(lo, hlo, hhi, hi)`: visit `[lo, hlo) ∪ [hhi, hi)` -/
def cuts (F : NF) (Cp Cn Bp Bn Ap An K a0 nz : Nat) : Nat × Nat × Nat × Nat :=
  (fun (S : Sh) =>
    cutHole F Cp Cn Bp Bn Ap An K S (Nat.mul 4 F.Dm)
      (cutLo F Cp Cn Bp Bn Ap An K a0 (outerLo S (Nat.div (Nat.sub F.tell 1) F.rE) a0 nz))
      (cutHi F Cp Cn Bp Bn Ap An K nz (outerHi S (Nat.div (Nat.sub F.tell 1) F.rE) a0 nz)))
  (mkSh Cp Cn Bp Bn Ap An K)

/-- the points `z' ∈ [a, b)` as pairs `(z' - K, K - z')` -/
def wsOf (K a b : Nat) : List (Nat × Nat) :=
  (List.range (Nat.sub b a)).map fun i => (Nat.sub (Nat.add a i) K, Nat.sub K (Nat.add a i))

/-- A2: the line `z ∈ [a0 - K, K]` with the certified shell cut -/
def lineSurvF (F : NF) (p : List (Nat × Nat)) (K a0 : Nat) : List (List Int) :=
  lineQ p.length p F.adjT fun Cp Cn Bp Bn Ap An =>
    (fun (c : Nat × Nat × Nat × Nat) =>
      lineSurv.lineOut p ((wsOf K c.1 c.2.1 ++ wsOf K c.2.2.1 c.2.2.2).filter fun w =>
        keepQ (mkL F p Cp Cn Bp Bn Ap An) w.1 w.2))
    (cuts F Cp Cn Bp Bn Ap An K a0 (Nat.add (Nat.mul 2 K) 1))

def surv3F (F : NF) (B : List Nat) : List (List Int) :=
  let K := B.getD 2 0
  lineSurvF F [(0, 0), (0, 0)] K (K + 1) ++
  ((rangePP (B.getD 1 0)).flatMap fun y => lineSurvF F [(0, 0), y] K 0) ++
  ((rangePP (B.getD 0 0)).flatMap fun x => (rangeZP (B.getD 1 0)).flatMap fun y => lineSurvF F [x, y] K 0)

/-! ### the rep and node enumerations on the fast path (same shapes as Check6) -/

def survXYF (R : Rep6) (x y : Nat × Nat) : List (List Int) :=
  (rangeZP (R.B.getD 2 0)).flatMap fun z => lineSurvF R.fast [x, y, z] (R.B.getD 3 0) 0

def survX0Y0F (R : Rep6) : List (List Int) :=
  lineSurvF R.fast [(0, 0), (0, 0), (0, 0)] (R.B.getD 3 0) (R.B.getD 3 0 + 1) ++
  ((rangePP (R.B.getD 2 0)).flatMap fun z => lineSurvF R.fast [(0, 0), (0, 0), z] (R.B.getD 3 0) 0)

def xyOKF (R : Rep6) (cs : List (List Int)) (x : Nat) (y : Int) : Bool :=
  survXYF R (x, 0) (pos y, neg y) == kidsXY cs x y

def x0y0OKF (R : Rep6) (cs : List (List Int)) : Bool := survX0Y0F R == kidsXY cs 0 0

def node3SurvOKF (P : Node3) : Bool := surv3F P.fast P.B == P.children.map (·.c)

def child6TopOKF (R : Rep6) (ch : Child6) : Bool :=
  ch.c.length == 4 &&
  forceI (quadL R.adj ch.c) fun N =>
  match ch.k with
  | .dead tau => deadOK lvlRep R.b R.adj R.wn ch.c tau N
  | .nadm M => mOK R.g M ch.c N && nadmOK (M.map (fun r => vecMat r R.b))
  | .node P => node3DataOK R ch.c N P && node3SurvOKF P

def chunkTopOKF (R : Rep6) (cs : List (List Int)) (a : Nat) (kids : List Child6) : Bool :=
  kids.map (·.c) == (cs.drop a).take kids.length && kids.all (child6TopOKF R)

/-! ### whole-rep check on the fast path (same shape as `checkRep6`) -/

def survSliceF (R : Rep6) (x : Nat × Nat) : List (List Int) :=
  let B := R.B
  let L := fun (p : List (Nat × Nat)) (K a0 : Nat) => lineSurvF R.fast p K a0
  if x.1 = 0 ∧ x.2 = 0 then
    L [(0, 0), (0, 0), (0, 0)] (B.getD 3 0) (B.getD 3 0 + 1) ++
    ((rangePP (B.getD 2 0)).flatMap fun z => L [(0, 0), (0, 0), z] (B.getD 3 0) 0) ++
    ((rangePP (B.getD 1 0)).flatMap fun y => (rangeZP (B.getD 2 0)).flatMap fun z =>
      L [(0, 0), y, z] (B.getD 3 0) 0)
  else
    (rangeZP (B.getD 1 0)).flatMap fun y => (rangeZP (B.getD 2 0)).flatMap fun z =>
      L [x, y, z] (B.getD 3 0) 0

def sliceOKF (R : Rep6) (cs : List (List Int)) (x : Nat) : Bool :=
  survSliceF R (x, 0) == kidsAt cs (x : Int)

def node3OKF (R : Rep6) (c : List Int) (N : Int) (P : Node3) : Bool :=
  node3DataOK R c N P && node3SurvOKF P && P.children.all (child3OK P)

def child6OKF (R : Rep6) (ch : Child6) : Bool :=
  ch.c.length == 4 &&
  forceI (quadL R.adj ch.c) fun N =>
  match ch.k with
  | .dead tau => deadOK lvlRep R.b R.adj R.wn ch.c tau N
  | .nadm M => mOK R.g M ch.c N && nadmOK (M.map (fun r => vecMat r R.b))
  | .node P => node3OKF R ch.c N P

def chunkOKF (R : Rep6) (cs : List (List Int)) (a : Nat) (kids : List Child6) : Bool :=
  kids.map (·.c) == (cs.drop a).take kids.length && kids.all (child6OKF R)

def checkRep6F (R : Rep6) (cs : List (List Int)) (kids : List Child6) : Bool :=
  repTopOK R && kidsShapeOK R cs &&
  (List.range (R.B.headD 0 + 1)).all (sliceOKF R cs) &&
  kids.length == cs.length && chunkOKF R cs 0 kids

end Gen6.FastC
