import LRSpectrumFull.Sext6.Gen6.LaneB.NodeChild6

/-!
# Lane B, n = 6, step 2: a leaf of a depth-3 node carries `v` on one line   (2026-12-10)

`leaf_line6`: with the leaf rows `bp = L.M · P.b` (accepted by `mOK` at the node), `v` is a nonzero multiple of
`lineVec bp c1 c2`, `(c1, c2) = ±bp hs₄`, normalised (first nonzero entry positive). Port of Gen5 `leaf_line`
(`vec_on_line` at flag depth 3 + 1).
-/

namespace Gen6

open Matrix

theorem lineVec_getD6 (bp : List (List Int)) (c1 c2 : Int) (j : Fin 6) :
    (lineVec bp c1 c2).getD j 0 = -c2 * LM bp 2 6 0 j + c1 * LM bp 2 6 1 j := by
  have hj : (j : Nat) < 6 := j.2
  simp [lineVec, LM, hj]

theorem leaf_line6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true)
    (M : List (List Int))
    (hM : mOK (rows3 P.g) M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      (0 < s * (LM (M.map fun r => vecMat r P.b) 2 6 *ᵥ hs 4) 0 ∨
        ((LM (M.map fun r => vecMat r P.b) 2 6 *ᵥ hs 4) 0 = 0 ∧
          0 < s * (LM (M.map fun r => vecMat r P.b) 2 6 *ᵥ hs 4) 1)) ∧
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ j : Fin 6, (v j : ℝ) = lam * ((lineVec (M.map fun r => vecMat r P.b)
        (s * (LM (M.map fun r => vecMat r P.b) 2 6 *ᵥ hs 4) 0)
        (s * (LM (M.map fun r => vecMat r P.b) 2 6 *ᵥ hs 4) 1)).getD j 0 : ℤ) := by
  obtain ⟨Mc, hU, hBort, hD, hMc, hMdet⟩ := node_child6 R hR v hs hF h0 h1 N4 P hP M hM
  obtain ⟨hG, horth⟩ := rows_gen v hs hF 2 2 (by norm_num) (by norm_num) _ hBort hD Mc hMc hMdet
  set bp := M.map fun r => vecMat r P.b
  set U := LM bp 2 6
  rw [← hU] at hG horth
  have hin : ∀ i, inner ℝ (Gen5.Flag.tl ((U.map (Int.cast : ℤ → ℝ)) i)) (Gen5.Flag.emb (hs (3 + 1))) =
      (((U *ᵥ hs 4) i : ℤ) : ℝ) := fun i => Gen5.Flag.inner_rows U i _
  obtain ⟨hne, lam, hlam⟩ := Gen5.Flag.vec_on_line v hs hF 3 (by norm_num) (by norm_num) _ hG horth
  rw [hin, hin] at hne hlam
  set c1 := (U *ᵥ hs 4) 0
  set c2 := (U *ᵥ hs 4) 1
  have hne' : c1 ≠ 0 ∨ c2 ≠ 0 := by
    rcases hne with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  obtain ⟨s, hs1, hnorm⟩ : ∃ s : Int, (s = 1 ∨ s = -1) ∧ (0 < s * c1 ∨ (c1 = 0 ∧ 0 < s * c2)) := by
    rcases lt_trichotomy c1 0 with h | h | h
    · exact ⟨-1, Or.inr rfl, Or.inl (by linarith)⟩
    · have h2 : c2 ≠ 0 := by rcases hne' with h' | h'; exact absurd h h'; exact h'
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · exact ⟨-1, Or.inr rfl, Or.inr ⟨h, by linarith⟩⟩
      · exact ⟨1, Or.inl rfl, Or.inr ⟨h, by linarith⟩⟩
    · exact ⟨1, Or.inl rfl, Or.inl (by linarith)⟩
  have hss : (s : ℝ) * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  refine ⟨s, hs1, hnorm, lam * s, ?_, fun j => ?_⟩
  · intro h0'
    apply hv
    funext j
    have := hlam j
    rcases mul_eq_zero.1 h0' with h | h
    · rw [h, zero_mul] at this; exact_mod_cast this
    · exfalso; rcases hs1 with rfl | rfl <;> norm_num at h
  · rw [hlam j, lineVec_getD6]
    simp only [map_apply]
    push_cast
    linear_combination (lam * (-(c2 : ℝ) * (U 0 j : ℝ) + (c1 : ℝ) * (U 1 j))) * (-hss)

end Gen6

#print axioms Gen6.leaf_line6
