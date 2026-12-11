import LRSpectrumFull.Sext6.Gen6.LaneB.ListMatB
import LRSpectrumFull.Sext6.Gen6.LaneB.PlaneGen
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Lane B, n = 6, step 2: critical children of a depth-3 node span `v`   (2026-12-10)

`crit_plane6`: flag `hs` through `v` with `hs 0 = h₁`, `hs 1 = h₂` of a rep `R` (`repDataOK`), node class
`c4 = R.b hs₂`, node `P` accepted by `node3DataOK R c4 N4`, and critical rows `M` accepted by
`mOK (rows3 P.g) M c3 (quad P.adj c3)` with `c3 = P.b hs₃`: `v` is a real combination of the rows of `M P.b`.
(Instance `n = 6, k = 2, m = 3` of `Flag.plane_gen`.)
-/

namespace Gen6

open Matrix

theorem mOK_parts (G M : List (List Int)) (c : List Int) (N : Int) (h : mOK G M c N = true) :
    M.length + 1 = c.length ∧ (∀ r ∈ M, r.length = c.length ∧ dot r c = 0) ∧
    detL M.length (M.map fun r => M.map fun s => dot r (matVec G s)) = N := by
  simp only [mOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem len3 (l : List Int) (h : l.length = 3) : ∃ a b c, l = [a, b, c] := List.length_eq_three.1 h

theorem LM3_eq (b0 b1 b2 : List Int) (h0 : b0.length = 6) (h1 : b1.length = 6) (h2 : b2.length = 6) :
    LM [b0, b1, b2] 3 6 * (LM [b0, b1, b2] 3 6)ᵀ =
      !![dot b0 b0, dot b0 b1, dot b0 b2; dot b1 b0, dot b1 b1, dot b1 b2; dot b2 b0, dot b2 b1, dot b2 b2] := by
  ext i j
  rw [mul_apply]
  fin_cases i <;> fin_cases j <;> simp [LM, dot_sum _ _ 6 h0 h0, dot_sum _ _ 6 h0 h1, dot_sum _ _ 6 h0 h2,
    dot_sum _ _ 6 h1 h0, dot_sum _ _ 6 h1 h1, dot_sum _ _ 6 h1 h2, dot_sum _ _ 6 h2 h0, dot_sum _ _ 6 h2 h1,
    dot_sum _ _ 6 h2 h2]

theorem crit_plane6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true)
    (M : List (List Int))
    (hM : mOK (rows3 P.g) M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true) :
    ∃ a : Fin 2 → ℝ, ∀ j, (v j : ℝ) = ∑ i, a i * (LM (M.map fun r => vecMat r P.b) 2 6 i j : ℝ) := by
  -- rep data
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have lh1 : R.h1.length = 6 := by tauto
  have lh2 : R.h2.length = 6 := by tauto
  have lb : R.b.length = 4 := by tauto
  have lbr : ∀ r ∈ R.b, r.length = 6 := by tauto
  have hort : ∀ r ∈ R.b, dot r R.h1 = 0 ∧ dot r R.h2 = 0 := by
    intro r hr; have := hR'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 r hr; simpa using this
  -- node data
  have hP' := hP
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP'
  have hPM : mOK R.g P.M [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 = true := by tauto
  have hPb : P.b = P.M.map (fun r => vecMat r R.b) := by tauto
  have hPg : P.g = flat (gram P.b) := by tauto
  have hPadj : P.adj = adj3 P.g := by tauto
  have hPD : P.D = det3 P.g := by tauto
  have hPD0 : 0 < P.D := by tauto
  obtain ⟨hPMl, hPMr, -⟩ := mOK_parts _ _ _ _ hPM
  simp only [List.length_cons, List.length_nil] at hPMl hPMr
  -- matrices
  have hBz : LM P.b 3 6 = LM P.M 3 4 * LM R.b 4 6 := by
    rw [hPb]; exact LM_map_vecMat _ _ 3 4 6 (by norm_num) (fun r hr => (hPMr r hr).1) lb lbr
  have hB0 : LM R.b 4 6 *ᵥ hs 0 = 0 := by
    rw [h0]; exact LM_mulVec_zero _ _ 4 6 lb (fun r hr => ⟨lbr r hr, (hort r hr).1⟩) lh1
  have hB1 : LM R.b 4 6 *ᵥ hs 1 = 0 := by
    rw [h1]; exact LM_mulVec_zero _ _ 4 6 lb (fun r hr => ⟨lbr r hr, (hort r hr).2⟩) lh2
  have hB2 : LM P.M 3 4 *ᵥ (LM R.b 4 6 *ᵥ hs 2) = 0 := by
    have := LM_mulVec_zero P.M _ 3 4 (by omega) (fun r hr => hPMr r hr) (by simp)
    convert this using 2
    funext i; fin_cases i <;> rfl
  have hBort : ∀ j, j < 2 + 1 → LM P.b 3 6 *ᵥ hs j = 0 := by
    intro j hj
    rw [hBz, ← mulVec_mulVec]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hB0, mulVec_zero]
    · rw [hB1, mulVec_zero]
    · exact hB2
  -- shapes of P.b
  have lPb : P.b.length = 3 := by rw [hPb, List.length_map]; omega
  have lPbr : ∀ r ∈ P.b, r.length = 6 := by
    intro r hr; rw [hPb, List.mem_map] at hr; obtain ⟨x, -, rfl⟩ := hr
    apply vecMat_length
    cases hb : R.b with
    | nil => rw [hb] at lb; simp at lb
    | cons y ys => exact lbr y (by simp [hb])
  obtain ⟨b0, b1, b2, hb3⟩ := List.length_eq_three.1 lPb
  have l0 := lPbr b0 (by simp [hb3])
  have l1 := lPbr b1 (by simp [hb3])
  have l2 := lPbr b2 (by simp [hb3])
  have hG := LM3_eq b0 b1 b2 l0 l1 l2
  rw [← hb3] at hG
  have hgl : P.g = [dot b0 b0, dot b0 b1, dot b0 b2, dot b1 b0, dot b1 b1, dot b1 b2, dot b2 b0, dot b2 b1,
      dot b2 b2] := by rw [hPg, hb3]; simp [gram, flat]
  have hD : 0 < (LM P.b 3 6 * (LM P.b 3 6)ᵀ).det := by
    rw [hG, det_fin_three]; rw [hPD, hgl] at hPD0; simp [det3] at hPD0 ⊢; linarith
  -- child rows
  obtain ⟨hMl, hMr, hMd⟩ := mOK_parts _ _ _ _ hM
  simp only [List.length_cons, List.length_nil] at hMl hMr
  have hMc : LM M 2 3 *ᵥ (LM P.b 3 6 *ᵥ hs 3) = 0 := by
    have := LM_mulVec_zero M _ 2 3 (by omega) (fun r hr => hMr r hr) (by simp)
    convert this using 2
    funext i; fin_cases i <;> rfl
  obtain ⟨u, w, hMuw⟩ := List.length_eq_two.1 (show M.length = 2 by omega)
  obtain ⟨u0, u1, u2, rfl⟩ := len3 u (by have := (hMr u (by simp [hMuw])).1; simpa using this)
  obtain ⟨w0, w1, w2, rfl⟩ := len3 w (by have := (hMr w (by simp [hMuw])).1; simpa using this)
  subst hMuw
  have hMdet : (LM [[u0, u1, u2], [w0, w1, w2]] 2 3 * (LM P.b 3 6 * (LM P.b 3 6)ᵀ) *
      (LM [[u0, u1, u2], [w0, w1, w2]] 2 3)ᵀ).det =
      (LM P.b 3 6 *ᵥ hs 3) ⬝ᵥ ((LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate *ᵥ (LM P.b 3 6 *ᵥ hs 3)) := by
    have e1 := hMd
    generalize LM P.b 3 6 *ᵥ hs 3 = z at e1 ⊢
    rw [hPadj, hgl] at e1
    rw [hG, adjugate_fin_three, det_fin_two]
    simp only [rows3, hgl] at e1
    simp [detL, dot, matVec, quad, adj3, List.range_succ, List.eraseIdx] at e1
    simp [LM, mul_apply, Fin.sum_univ_three, mulVec, dotProduct, transpose_apply]
    linear_combination e1
  obtain ⟨a, ha⟩ := Gen5.Flag.plane_gen v hs hF 2 2 (by norm_num) (by norm_num) (LM P.b 3 6) hBort hD
    (LM [[u0, u1, u2], [w0, w1, w2]] 2 3) hMc hMdet
  refine ⟨a, fun j => ?_⟩
  rw [ha j, LM_map_vecMat _ _ 2 3 6 (by norm_num) (by simp) lPb lPbr]

end Gen6

#print axioms Gen6.crit_plane6
