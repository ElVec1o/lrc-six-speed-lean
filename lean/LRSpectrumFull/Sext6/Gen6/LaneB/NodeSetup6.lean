import LRSpectrumFull.Sext6.Gen6.LaneB.CritPlane6

/-!
# Lane B, n = 6: shared facts about an accepted depth-3 node   (2026-12-10)

`node_setup6`: from `repDataOK R`, `node3DataOK R c4 N4 P` (with `c4 = R.b hs₂`) and a flag with `hs₀ = h₁`, `hs₁ = h₂`:
`P.b = [b0, b1, b2]` (rows of length 6), the node rows are `⊥ hs₀, hs₁, hs₂`, the Gram matrix is explicit,
`P.g`, `P.adj`, `P.D`, `P.wn` are the explicit Gram / adjugate / determinant / weights, and `P.D > 0`.
-/

namespace Gen6

open Matrix

theorem node_setup6 (R : Rep6) (hR : repDataOK R = true) (hs : ℕ → Fin 6 → ℤ)
    (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6) (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) :
    ∃ b0 b1 b2 : List Int, P.b = [b0, b1, b2] ∧ b0.length = 6 ∧ b1.length = 6 ∧ b2.length = 6 ∧
      (∀ j, j < 2 + 1 → LM P.b 3 6 *ᵥ hs j = 0) ∧
      LM P.b 3 6 * (LM P.b 3 6)ᵀ =
        !![dot b0 b0, dot b0 b1, dot b0 b2; dot b1 b0, dot b1 b1, dot b1 b2; dot b2 b0, dot b2 b1, dot b2 b2] ∧
      P.g = [dot b0 b0, dot b0 b1, dot b0 b2, dot b1 b0, dot b1 b1, dot b1 b2, dot b2 b0, dot b2 b1, dot b2 b2] ∧
      P.adj = adj3 P.g ∧ P.D = det3 P.g ∧ 0 < P.D ∧
      P.wn = (List.range 6).map (fun j => quad P.adj (col P.b j)) := by
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have lh1 : R.h1.length = 6 := by tauto
  have lh2 : R.h2.length = 6 := by tauto
  have lb : R.b.length = 4 := by tauto
  have lbr : ∀ r ∈ R.b, r.length = 6 := by tauto
  have hort : ∀ r ∈ R.b, dot r R.h1 = 0 ∧ dot r R.h2 = 0 := by
    intro r hr; have := hR'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 r hr; simpa using this
  have hP' := hP
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP'
  have hPM : mOK R.g P.M [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 = true := by tauto
  have hPb : P.b = P.M.map (fun r => vecMat r R.b) := by tauto
  have hPg : P.g = flat (gram P.b) := by tauto
  have hPadj : P.adj = adj3 P.g := by tauto
  have hPD : P.D = det3 P.g := by tauto
  have hPD0 : 0 < P.D := by tauto
  have hwn : P.wn = (List.range 6).map (fun j => quad P.adj (col P.b j)) := by tauto
  obtain ⟨hPMl, hPMr, -⟩ := mOK_parts _ _ _ _ hPM
  simp only [List.length_cons, List.length_nil] at hPMl hPMr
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
  exact ⟨b0, b1, b2, hb3, l0, l1, l2, hBort, hG, hgl, hPadj, hPD, hPD0, hwn⟩

end Gen6

#print axioms Gen6.node_setup6
