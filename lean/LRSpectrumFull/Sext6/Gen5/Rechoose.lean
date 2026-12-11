import LRSpectrumFull.Sext6.Gen5.FlagEx

/-!
# Gen5: re-choosing `h₂` inside `L₂` (generic `n`)   (2026-12-10)

`flag_rechoose`: replacing `h₂` by `s h₂ + a h₁` (`s = ±1`, `a ∈ ℤ`) keeps a flag a flag.
-/

namespace Gen5.Flag

open RealInnerProductSpace

variable {n : ℕ}

theorem flag_rechoose (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (hn : 1 < n - 1)
    (s a : ℤ) (hs1 : s * s = 1) :
    IsFlag v (fun i => if i = 1 then s • hs 1 + a • hs 0 else hs i) := by
  classical
  set hs' : ℕ → Fin n → ℤ := fun i => if i = 1 then s • hs 1 + a • hs 0 else hs i
  have h0 : hs' 0 = hs 0 := by simp [hs']
  have h1 : hs' 1 = s • hs 1 + a • hs 0 := by simp [hs']
  have hne : ∀ i, i ≠ 1 → hs' i = hs i := fun i hi => by simp [hs', hi]
  have sR : (s : ℝ) * s = 1 := by exact_mod_cast hs1
  have hemb1 : emb (hs' 1) = (s : ℝ) • emb (hs 1) + (a : ℝ) • emb (hs 0) := by
    rw [h1]; ext j; simp [emb]
  -- spans agree
  have hLsp : ∀ k, Lsp hs' k = Lsp hs k := by
    intro k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · simp only [Lsp]; congr 2
      apply Finset.image_congr; intro j hj
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simp [hne j (by omega)]
    · apply le_antisymm
      · rw [Lsp, Submodule.span_le]
        intro x hx
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        by_cases hj1 : j = 1
        · subst hj1; rw [hemb1]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_Lsp_of_lt hs (by omega)))
            (Submodule.smul_mem _ _ (mem_Lsp_of_lt hs (by omega)))
        · rw [hne j hj1]; exact mem_Lsp_of_lt hs hj
      · rw [Lsp, Submodule.span_le]
        intro x hx
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        by_cases hj1 : j = 1
        · subst hj1
          have e : emb (hs 1) = (s : ℝ) • emb (hs' 1) - ((s : ℝ) * a) • emb (hs' 0) := by
            rw [hemb1, h0, smul_add, smul_smul, sR, one_smul, smul_smul]; abel
          rw [e]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_Lsp_of_lt hs' (by omega)))
            (Submodule.smul_mem _ _ (mem_Lsp_of_lt hs' (by omega)))
        · rw [← hne j hj1]; exact mem_Lsp_of_lt hs' hj
  have hproj : ∀ k x, proj hs' k x = proj hs k x := fun k x => by simp only [proj, hLsp]
  have hnorm : ∀ i, ‖proj hs i (emb (hs' i))‖ = ‖proj hs i (emb (hs i))‖ := by
    intro i
    by_cases hi : i = 1
    · subst hi
      rw [hemb1]
      have hz : proj hs 1 (emb (hs 0)) = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero (mem_Lsp_of_lt hs (by norm_num))
      simp only [proj, map_add, map_smul] at hz ⊢
      rw [hz, smul_zero, add_zero, norm_smul]
      have : ‖(s : ℝ)‖ = 1 := by
        rw [Real.norm_eq_abs]
        have : (s : ℝ) ^ 2 = 1 := by nlinarith
        have := abs_mul_abs_self (s : ℝ); nlinarith [abs_nonneg (s : ℝ), sq_abs (s : ℝ)]
      rw [this, one_mul]
    · rw [hne i hi]
  refine ⟨fun i hi => ?_, ?_, fun h hh => ?_, fun k hk h hh hp => ?_⟩
  · by_cases hi1 : i = 1
    · subst hi1; rw [h1]
      have m1 := hF.mem 1 hn; have m0 := hF.mem 0 (by omega)
      simp only [Lrel, Set.mem_setOf_eq] at m1 m0 ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum, m1, m0, mul_zero, add_zero]
    · rw [hne i hi1]; exact hF.mem i hi
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have i1 : (1 : ℕ) < n - 1 := hn
    set j1 : Fin (n - 1) := ⟨1, hn⟩
    set j0 : Fin (n - 1) := ⟨0, by omega⟩
    -- rewrite in the old family
    set c' : Fin (n - 1) → ℝ := fun i => if i = j1 then c j1 * s else if i = j0 then c j0 + c j1 * a else c i
    have hc' : ∑ i, c' i • emb (hs i) = 0 := by
      rw [← hc]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1), ← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
      have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ (by simp [hj01] : j0 ∈ Finset.univ.erase j1),
        ← Finset.add_sum_erase _ _ (by simp [hj01] : j0 ∈ Finset.univ.erase j1)]
      have hrest : ∑ x ∈ (Finset.univ.erase j1).erase j0, c' x • emb (hs x) =
          ∑ x ∈ (Finset.univ.erase j1).erase j0, c x • emb (hs' x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_erase] at hx
        have hx1 : (x : ℕ) ≠ 1 := fun h => hx.2.1 (Fin.ext h)
        have hx0 : x ≠ j0 := hx.1
        simp only [c', hx.2.1, hx0, if_false, hne x hx1]
      rw [hrest]
      simp only [c', if_true, hj01, if_false, show ((j1 : ℕ)) = 1 from rfl, show ((j0 : ℕ)) = 0 from rfl, h0, hemb1]
      rw [smul_add, smul_smul, smul_smul, add_smul]; abel
    have hz := Fintype.linearIndependent_iff.1 hF.indep c' hc'
    have hc1 : c j1 = 0 := by
      have := hz j1; simp only [c', if_true] at this
      have : c j1 * s * s = 0 := by rw [this, zero_mul]
      rwa [mul_assoc, sR, mul_one] at this
    intro i
    by_cases hi1 : i = j1
    · rw [hi1, hc1]
    · by_cases hi0 : i = j0
      · have := hz j0
        have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
        simp only [c', hj01, if_false, if_true, hc1, zero_mul, add_zero] at this
        rw [hi0, this]
      · have := hz i; simpa [c', hi1, hi0] using this
  · obtain ⟨c, hc⟩ := hF.span h hh
    set j1 : Fin (n - 1) := ⟨1, hn⟩
    set j0 : Fin (n - 1) := ⟨0, by omega⟩
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    refine ⟨fun i => if i = j1 then s * c j1 else if i = j0 then c j0 - a * s * c j1 else c i, ?_⟩
    rw [hc]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1), ← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
      ← Finset.add_sum_erase _ _ (by simp [hj01] : j0 ∈ Finset.univ.erase j1),
      ← Finset.add_sum_erase _ _ (by simp [hj01] : j0 ∈ Finset.univ.erase j1)]
    have hrest : ∑ x ∈ (Finset.univ.erase j1).erase j0, c x • hs x =
        ∑ x ∈ (Finset.univ.erase j1).erase j0,
          (if x = j1 then s * c j1 else if x = j0 then c j0 - a * s * c j1 else c x) • hs' x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_erase] at hx
      have hx1 : (x : ℕ) ≠ 1 := fun h => hx.2.1 (Fin.ext h)
      simp only [hx.2.1, hx.1, if_false, hne x hx1]
    rw [hrest]
    simp only [if_true, hj01, if_false, show ((j1 : ℕ)) = 1 from rfl, show ((j0 : ℕ)) = 0 from rfl, h0, h1]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : c j1 * hs 1 j = s * c j1 * (s * hs 1 j) := by
      calc c j1 * hs 1 j = (s * s) * (c j1 * hs 1 j) := by rw [hs1, one_mul]
        _ = _ := by ring
    rw [this]; ring
  · rw [hproj] at hp ⊢
    rw [hproj, hnorm]
    exact hF.short k hk h hh hp

end Gen5.Flag
