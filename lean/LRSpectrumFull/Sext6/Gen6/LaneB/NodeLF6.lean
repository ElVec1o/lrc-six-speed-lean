import LRSpectrumFull.Sext6.Gen6.LaneB.NodeCore6
import LRSpectrumFull.Sext6.Gen6.FableP.Bordered

/-!
# Lane B (2026-12-10): the depth-3 node as an `LFacts` instance

`node_lfacts6`: a flag through a certified rep and node gives
`LFacts hs 2 3 (LM P.b 3 6) adj(G) P.D R.D (LV P.e 6)`.
-/

namespace Gen6

open Matrix

theorem node_lfacts6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) :
    Gen5.Flag.LFacts hs 2 3 (LM P.b 3 6) (LM P.b 3 6 * (LM P.b 3 6)ᵀ).adjugate P.D R.D (LV P.e 6) := by
  obtain ⟨b0, b1, b2, hb3, l0, l1, l2, hBort, -⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  obtain ⟨-, hdet, hPD0, -⟩ := node_core6 R hR v hs hF h0 h1 N4 P hP
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have lh1 : R.h1.length = 6 := by tauto
  have lh2 : R.h2.length = 6 := by tauto
  have lb : R.b.length = 4 := by tauto
  have lbr : ∀ r ∈ R.b, r.length = 6 := by tauto
  have hRD : 0 < R.D := by tauto
  have hort : ∀ r ∈ R.b, dot r R.h1 = 0 ∧ dot r R.h2 = 0 := by
    intro r hr; have := hR'.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 r hr; simpa using this
  have hP' := hP
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP'
  have hy4 : P.y.length = 4 := by tauto
  have hyc : dot P.y [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] = 1 := by tauto
  have hPe : P.e = vecMat P.y R.b := by tauto
  have hbord : R.D = detL 4 (gram (P.b ++ [P.e])) := by tauto
  have hB0 : LM R.b 4 6 *ᵥ hs 0 = 0 := by
    rw [h0]; exact LM_mulVec_zero _ _ 4 6 lb (fun r hr => ⟨lbr r hr, (hort r hr).1⟩) lh1
  have hB1 : LM R.b 4 6 *ᵥ hs 1 = 0 := by
    rw [h1]; exact LM_mulVec_zero _ _ 4 6 lb (fun r hr => ⟨lbr r hr, (hort r hr).2⟩) lh2
  have hRb0 : (R.b.headD []).length = 6 := by
    cases hb : R.b with
    | nil => rw [hb] at lb; simp at lb
    | cons y ys => exact lbr y (by simp [hb])
  have le : P.e.length = 6 := by rw [hPe]; exact vecMat_length _ _ 6 hRb0
  -- e · h = y · (B_R h)
  have heh : ∀ h : Fin 6 → ℤ, ∑ i, LV P.e 6 i * h i = ∑ l : Fin 4, P.y.getD l 0 * (LM R.b 4 6 *ᵥ h) l := by
    intro h
    simp only [LV, hPe]
    simp only [vecMat_getD P.y R.b 4 6 (by norm_num) hy4 lb lbr, mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum, LM]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have lPbr : ∀ r ∈ P.b, r.length = 6 := by
    intro r hr; rw [hb3] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  refine ⟨by norm_num, by norm_num, hBort, hdet, hPD0, rfl, fun j hj => ?_, ?_, ?_, hRD⟩
  · rw [heh]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [hB0]
    · simp [hB1]
  · rw [heh]
    obtain ⟨y0, y1, y2, y3, hy⟩ : ∃ y0 y1 y2 y3, P.y = [y0, y1, y2, y3] := by
      match h : P.y, hy4 with
      | [y0, y1, y2, y3], _ => exact ⟨y0, y1, y2, y3, rfl⟩
    rw [hy] at hyc ⊢
    simp [dot] at hyc
    simp [Fin.sum_univ_four]
    linarith
  · have hb := bordered_detL P.b P.e 3 6 (by rw [hb3]; rfl) lPbr le (by rw [hdet]; exact hPD0.ne')
    rw [hdet] at hb
    rw [hbord, hb]

end Gen6

#print axioms Gen6.node_lfacts6
