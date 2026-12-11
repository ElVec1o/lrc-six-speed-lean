import LRSpectrumFull.Sext6.Gen6.LaneB.CritPlane6

/-!
# Lane B, n = 6, step 2: non-admissible children of a depth-3 node   (2026-12-10)

`nadm_cols`: if `v` is a real combination of the rows of `bp` (2 rows) and `nadmOK bp`, then `v` has a zero entry or two
entries of equal absolute value. `nadm_node6`: with `crit_plane6` (same `mOK` test), a `nadm` child of a node cannot carry
an admissible `v`.
-/

namespace Gen6

open Matrix

theorem colL_eq (bp : List (List Int)) (hl : bp.length = 2) (j : ℕ) : col bp j = [(bp.getD 0 []).getD j 0, (bp.getD 1 []).getD j 0] := by
  obtain ⟨r0, r1, rfl⟩ := List.length_eq_two.1 hl
  simp [col]

theorem nadm_cols (bp : List (List Int)) (hl : bp.length = 2) (h : nadmOK bp = true) (v : Fin 6 → ℤ) (a : Fin 2 → ℝ)
    (ha : ∀ j, (v j : ℝ) = ∑ i, a i * (LM bp 2 6 i j : ℝ)) :
    (∃ j, v j = 0) ∨ ∃ j l, j ≠ l ∧ (v j).natAbs = (v l).natAbs := by
  have hv : ∀ j : Fin 6, (v j : ℝ) = a 0 * (bp.getD 0 []).getD j 0 + a 1 * (bp.getD 1 []).getD j 0 := by
    intro j; rw [ha j, Fin.sum_univ_two]; rfl
  simp only [nadmOK, Bool.or_eq_true, List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨j, hj, hz⟩ | ⟨j, hj, l, hl', hjl, he⟩
  · left; refine ⟨⟨j, hj⟩, ?_⟩
    rw [colL_eq bp hl] at hz
    have e0 := hz ((bp.getD 0 []).getD j 0) (by simp)
    have e1 := hz ((bp.getD 1 []).getD j 0) (by simp)
    have := hv ⟨j, hj⟩; simp only at this; rw [e0, e1] at this; simp at this; exact_mod_cast this
  · right; refine ⟨⟨j, hj⟩, ⟨l, hl'⟩, by intro e; simp at e; omega, ?_⟩
    rw [colL_eq bp hl, colL_eq bp hl] at he
    have hj' := hv ⟨j, hj⟩; have hl'' := hv ⟨l, hl'⟩
    simp only at hj' hl''
    rcases he with he | he
    · simp only [List.cons.injEq, and_true] at he
      rw [he.1, he.2] at hj'
      have : v ⟨j, hj⟩ = v ⟨l, hl'⟩ := by exact_mod_cast hj'.trans hl''.symm
      rw [this]
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
      rw [he.1, he.2] at hj'
      have : v ⟨j, hj⟩ = -v ⟨l, hl'⟩ := by
        have : (v ⟨j, hj⟩ : ℝ) = -(v ⟨l, hl'⟩ : ℝ) := by rw [hj', hl'']; push_cast; ring
        exact_mod_cast this
      rw [this, Int.natAbs_neg]

/-- **Non-admissible node child.** -/
theorem nadm_node6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true)
    (M : List (List Int))
    (hM : mOK (rows3 P.g) M [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) = true)
    (hN : nadmOK (M.map fun r => vecMat r P.b) = true) :
    (∃ j, v j = 0) ∨ ∃ j l, j ≠ l ∧ (v j).natAbs = (v l).natAbs := by
  obtain ⟨a, ha⟩ := crit_plane6 R hR v hs hF h0 h1 N4 P hP M hM
  obtain ⟨hMl, -, -⟩ := mOK_parts _ _ _ _ hM
  simp only [List.length_cons, List.length_nil] at hMl
  exact nadm_cols _ (by simp; omega) hN v a ha

end Gen6

#print axioms Gen6.nadm_node6
