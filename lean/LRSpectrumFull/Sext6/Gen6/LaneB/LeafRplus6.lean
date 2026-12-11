import LRSpectrumFull.Sext6.Gen6.LaneB.LeafPoly6

/-!
# Lane B, n = 6, step 2: R+ at a node leaf (R+ clause of `keepI2`)   (2026-12-10)
Port of Gen5 `leaf_rplus`: `rplus_link_int` at depth `k = 3`, `e' = y·P.b`, `D'_m = P.D` (bordered Gram, `leafOK`).
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem dist_neg6 (x D : Int) (hD : 0 < D) : dist (-x) D = dist x D := by
  have h1 := Int.emod_nonneg x hD.ne'
  have h2 := Int.emod_lt_of_pos x hD
  have hx := Int.ediv_add_emod x D
  have e : -x = (D - x % D) + D * (-(x / D) - 1) := by linarith
  unfold dist
  rw [e, Int.add_mul_emod_self_left]
  by_cases h0 : x % D = 0
  · rw [h0, sub_zero, Int.emod_self]; simp
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [min_comm]; congr 1; ring

theorem dot_comm6' (x y : List Int) : dot x y = dot y x := dot_comm6 x y

theorem leaf_rplus6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hM : mOK (rows3 P.g) L.M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (hy : L.y.length = 3)
    (hyc : dot L.y [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2] = 1)
    (hbord : P.D = det3 (flat (gram ((leafData P.b P.D L).bp ++ [vecMat L.y P.b]))))
    (s : Int) (hs1 : s = 1 ∨ s = -1) :
    (leafData P.b P.D L).D * (leafData P.b P.D L).D ≤
      adjN2 (leafData P.b P.D L) (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0)
        (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1) * (leafData P.b P.D L).Dm +
      dist (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0 * (leafData P.b P.D L).ab.getD 0 0 +
        s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1 * (leafData P.b P.D L).ab.getD 1 0) (leafData P.b P.D L).D *
      dist (s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 0 * (leafData P.b P.D L).ab.getD 0 0 +
        s * (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs 4) 1 * (leafData P.b P.D L).ab.getD 1 0) (leafData P.b P.D L).D := by
  obtain ⟨hspan, eD, hDpos, hPD0, eN, -, -⟩ := leaf_setup6 R hR v hs hF h0 h1 N4 P hP L hM
  obtain ⟨b0, b1, b2, hb3, lb0, lb1, lb2, hBort, -⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  obtain ⟨y0, y1, y2, hyl⟩ := List.length_eq_three.1 hy
  obtain ⟨hMl, -, -⟩ := mOK_parts _ _ _ _ hM
  simp only [List.length_cons, List.length_nil] at hMl
  obtain ⟨m0, m1, hLM⟩ := List.length_eq_two.1 (show L.M.length = 2 by omega)
  have lPb0 : (P.b.headD []).length = 6 := by rw [hb3]; exact lb0
  set d := leafData P.b P.D L
  set U := LM d.bp 2 6
  set Bz := LM P.b 3 6
  set ee := vecMat L.y P.b
  set ep : Fin 6 → ℤ := LV ee 6
  have le : ee.length = 6 := vecMat_length _ _ 6 lPb0
  have hep : ∀ j, ep j = y0 * Bz 0 j + y1 * Bz 1 j + y2 * Bz 2 j := by
    intro j
    have hj : (j : Nat) < b0.length := by rw [lb0]; exact j.2
    simp [ep, ee, LV, hyl, vecMat, hb3, lb0, col, dot, Bz, LM, hj]
    ring
  have hsumep : ∀ w : Fin 6 → ℤ, ∑ i, ep i * w i = y0 * (Bz *ᵥ w) 0 + y1 * (Bz *ᵥ w) 1 + y2 * (Bz *ᵥ w) 2 := by
    intro w; simp only [hep, mulVec, dotProduct, Fin.sum_univ_six]; ring
  set u0 := vecMat m0 P.b
  set u1 := vecMat m1 P.b
  have l0 : u0.length = 6 := vecMat_length _ _ 6 lPb0
  have l1 : u1.length = 6 := vecMat_length _ _ 6 lPb0
  have hbp : d.bp = [u0, u1] := by simp [d, leafData, hLM, u0, u1]
  have hUe : ∀ i : Fin 2, (U *ᵥ ep) i = dot (d.bp.getD i []) ee := by
    intro i; rw [dot_prefix6 _ _ (m := 6) le]; rfl
  have hGe : ∀ i i' : Fin 2, (U * Uᵀ) i i' = dot (d.bp.getD i []) (d.bp.getD i' []) := by
    intro i i'
    have hl : (d.bp.getD i' []).length = 6 := by rw [hbp]; fin_cases i' <;> simp [l0, l1]
    rw [dot_prefix6 _ _ (m := 6) hl, mul_apply]; rfl
  have hee : ep ⬝ᵥ ep = dot ee ee := by rw [dot_prefix6 _ _ (m := 6) le]; rfl
  have c01 : dot u1 u0 = dot u0 u1 := dot_comm6 _ _
  have c0e : dot ee u0 = dot u0 ee := dot_comm6 _ _
  have c1e : dot ee u1 = dot u1 ee := dot_comm6 _ _
  have hUv : U *ᵥ ep = ![dot u0 ee, dot u1 ee] := by
    ext i; fin_cases i <;> simp [hUe, hbp]
  have hadjU : (U * Uᵀ).adjugate = !![dot u1 u1, -dot u0 u1; -dot u0 u1, dot u0 u0] := by
    rw [adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [hGe, hbp, c01]
  have eDm : (U * Uᵀ).det * (ep ⬝ᵥ ep) - (U *ᵥ ep) ⬝ᵥ ((U * Uᵀ).adjugate *ᵥ (U *ᵥ ep)) = P.D := by
    rw [hbord, hbp, hee, hadjU, det_fin_two, hUv]
    simp only [hGe, hbp]
    simp [gram, flat, det3, dotProduct, mulVec, Fin.sum_univ_two, c01, c0e, c1e]
    ring
  have eA : (U *ᵥ hs 4) ⬝ᵥ ((U * Uᵀ).adjugate *ᵥ (U *ᵥ ep)) =
      (U *ᵥ hs 4) 0 * d.ab.getD 0 0 + (U *ᵥ hs 4) 1 * d.ab.getD 1 0 := by
    rw [hadjU, hUv]
    simp [d, leafData, hLM, matVec, dotProduct, mulVec, Fin.sum_univ_two, c01]
    simp only [u0, u1, ee]
    ring
  have key := Gen5.Flag.rplus_link_int v hs hF 3 (by norm_num) U hspan (by rw [eD]; exact hDpos) ep
    (by
      intro j hj
      have hz := hBort j (by omega)
      rw [hsumep, hz]; simp)
    (by
      rw [hsumep]
      have := hyc; simp [hyl, dot] at this; linarith)
    (Gen5.Flag.proj_ne_zero v hs hF 3 (by norm_num)) (Gen5.Flag.proj_ne_zero v hs hF 4 (by norm_num))
    (by rw [eDm]; exact hPD0)
  rw [eDm, eN, eA, eD] at key
  have hsgnA : dist (s * (U *ᵥ hs 4) 0 * d.ab.getD 0 0 + s * (U *ᵥ hs 4) 1 * d.ab.getD 1 0) d.D =
      dist ((U *ᵥ hs 4) 0 * d.ab.getD 0 0 + (U *ᵥ hs 4) 1 * d.ab.getD 1 0) d.D := by
    rcases hs1 with rfl | rfl
    · simp
    · rw [← dist_neg6 _ _ hDpos]; congr 1; ring
  rw [adjN2_sgn _ _ _ _ hs1, hsgnA, show d.Dm = P.D from rfl]
  exact key

end Gen6

#print axioms Gen6.leaf_rplus6
