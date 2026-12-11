import LRSpectrumFull.Sext6.Gen6.LaneA.Fast6

/-!
# Gen6 lane A: the `mkNF` record evaluates the integer clauses (generic in the class length)   (2026-12-10)

`keepF_mkNF`: for ANY level constants `Lv`, a symmetric list matrix `adj` (`m × m`) and a class `x` of length `m`,
the integer clauses (ellipsoid, KZ, gcd, R+, U, (S) per ball) imply `keepF b J (mkNF Lv adj ab D Dm r balls b J) (x.map pn)`.
Serves the top node (m = 5), the rep (m = 4) and the node (m = 3, lane B `NodeTests6`).
-/

namespace Gen6.Fast

open Gen6

theorem dot_range : ∀ (l1 l2 : List Int),
    dot l1 l2 = ∑ j ∈ Finset.range l2.length, l1.getD j 0 * l2.getD j 0
  | [], l2 => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: as, b :: bs => by
    rw [dot, dot_range as bs, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem dot_range_left (l1 l2 : List Int) (m : Nat) (h1 : l1.length = m) (h2 : l2.length = m) :
    dot l1 l2 = ∑ j ∈ Finset.range m, l1.getD j 0 * l2.getD j 0 := by
  rw [dot_range, h2]

/-- `quadI` of the doubled upper-triangular table is the list quadratic form (symmetric `adj`). -/
theorem quadI_mkAdjT_quadL (A : List (List Int)) (m : Nat) (x : List Int) (hx : x.length = m)
    (hA : A.length = m) (hsym : ∀ i j, ent A i j = ent A j i) :
    quadI (x.map pn) (mkAdjT A m) = quadL A x := by
  rw [quadI_mkAdjT, upper_sum_eq m (ent A) hsym (fun i => x.getD i 0), quadL,
    dot_range_left x _ m hx (by simp [matVec, hA])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < A.length := by rw [hA]; exact Finset.mem_range.1 hi
  have e : (matVec A x).getD i 0 = dot (A.getD i []) x := by
    simp [matVec, List.getD_eq_getElem?_getD, hi']
  rw [e, dot_range, hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ent]; ring

theorem map_toNat_pn (t : List Int) (h : ∀ x ∈ t, 0 ≤ x) : t.map (fun x => (x.toNat, 0)) = t.map pn := by
  apply List.map_congr_left
  intro x hx
  have := h x hx
  simp only [pn, pos, neg]; ext <;> simp <;> omega

/-- **mkNF field link** (generic in the class length). -/
theorem keepF_mkNF (Lv : Lvl) (adj : List (List Int)) (ab : List Int) (D Dm r : Int) (balls : List Ball)
    (b : List (List Int)) (J : List (Nat × List Int)) (x : List Int)
    (hx : x.length = ab.length) (hA : adj.length = ab.length) (hsym : ∀ i j, ent adj i j = ent adj j i)
    (hD : 0 < D) (hDm : 0 < Dm) (hcd : 0 ≤ Lv.cd) (hcn : 0 ≤ Lv.cn) (hsq : 0 ≤ Lv.sq) (hs3 : 0 ≤ Lv.s3)
    (hbt : ∀ bl ∈ balls, ∀ y ∈ bl.t, 0 ≤ y)
    (hE : 4 * Lv.cd * r * r * quadL adj x < Lv.cn * D * P60)
    (hR : 3 * D * D ≤ 4 * Dm * quadL adj x)
    (hg : gcdL x = 1)
    (hP : D * D ≤ quadL adj x * Dm + dist (dot x ab) D * dist (dot x ab) D)
    (hU : uKeep b J x = true)
    (hS : ∀ bl ∈ balls, Lv.s3 * (bl.r * bl.r) * quadL adj x <
      Lv.sq * D * P60 + Lv.s3 * D * ((uS (dot x bl.t) : Int) * (uS (dot x bl.t) : Int))) :
    keepF b J (mkNF Lv adj ab D Dm r balls b J) (x.map pn) = true := by
  set F := mkNF Lv adj ab D Dm r balls b J
  have hq : quadI (x.map pn) F.adjT = quadL adj x := quadI_mkAdjT_quadL adj ab.length x hx hA hsym
  have hab : dotI (x.map pn) F.ab = dot x ab := dotI_pn x ab
  set N := quadL adj x
  have hN : 0 ≤ N := by nlinarith
  have hP60 : (0 : Int) < P60 := by norm_num [P60]
  have hFD : (F.D : Int) = D := by simp only [F, mkNF]; omega
  apply keepF_of b J F x _ (by simp only [F, mkNF]; omega)
  right
  rw [hq, hab]
  have n1 : 0 ≤ 4 * Lv.cd * r * r := by
    have := mul_self_nonneg r; nlinarith
  have n2 : 0 ≤ Lv.cn * D * P60 := mul_nonneg (mul_nonneg hcn hD.le) hP60.le
  have n3 : 0 ≤ 3 * D * D := by nlinarith
  have n4 : 0 ≤ D * D := by nlinarith
  have n5 : 0 ≤ Lv.sq * D * P60 := mul_nonneg (mul_nonneg hsq hD.le) hP60.le
  have n6 : 0 ≤ Lv.s3 * D := mul_nonneg hs3 hD.le
  have hd0 : 0 ≤ dist (dot x ab) D := by
    unfold dist; exact le_min (Int.emod_nonneg _ hD.ne') (by have := Int.emod_lt_of_pos (dot x ab) hD; omega)
  refine ⟨?_, ?_, hg, ?_, hU, ?_⟩
  · simp only [F, mkNF]
    zify [hN]
    simp only [Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2, Int.toNat_of_nonneg hN]
    linarith
  · simp only [F, mkNF]
    zify [hN]
    simp only [Int.toNat_of_nonneg n3, Int.toNat_of_nonneg hDm.le, Int.toNat_of_nonneg hN]
    linarith
  · simp only [F, mkNF]
    zify [hN]
    simp only [Int.toNat_of_nonneg n4, Int.toNat_of_nonneg hDm.le, Int.toNat_of_nonneg hN,
      Int.toNat_of_nonneg hd0, Int.toNat_of_nonneg hD.le]
    linarith
  · intro bl hbl
    simp only [F, mkNF, List.mem_map] at hbl
    obtain ⟨bb, hbb, rfl⟩ := hbl
    rw [map_toNat_pn bb.t (hbt bb hbb), dotI_pn]
    have h := hS bb hbb
    have n7 : 0 ≤ Lv.s3 * bb.r * bb.r := by
      have := mul_self_nonneg bb.r; nlinarith
    simp only [F, mkNF]
    zify [hN]
    simp only [Int.toNat_of_nonneg n5, Int.toNat_of_nonneg n6, Int.toNat_of_nonneg n7, Int.toNat_of_nonneg hN]
    nlinarith

end Gen6.Fast

#print axioms Gen6.Fast.keepF_mkNF
#print axioms Gen6.Fast.quadI_mkAdjT_quadL
