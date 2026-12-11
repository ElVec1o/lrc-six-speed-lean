import LRSpectrumFull.Sext6.Gen5.FlagEx

/-!
# Gen5: negating one flag vector keeps a flag (generic `n`)   (2026-12-10)
-/

namespace Gen5.Flag

open RealInnerProductSpace

variable {n : ℕ}

theorem flag_neg (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) :
    IsFlag v (fun i => if i = k then -hs k else hs i) := by
  classical
  set hs' : ℕ → Fin n → ℤ := fun i => if i = k then -hs k else hs i
  have hk' : hs' k = -hs k := by simp [hs']
  have hne : ∀ i, i ≠ k → hs' i = hs i := fun i hi => by simp [hs', hi]
  have hemb : ∀ i, emb (hs' i) = (if i = k then (-1 : ℝ) else 1) • emb (hs i) := by
    intro i
    by_cases hi : i = k
    · subst hi; rw [hk', if_pos rfl]; ext j; simp [emb]
    · rw [hne i hi, if_neg hi, one_smul]
  have hLsp : ∀ j, Lsp hs' j = Lsp hs j := by
    intro j
    apply le_antisymm
    · rw [Lsp, Submodule.span_le]
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hemb]; exact Submodule.smul_mem _ _ (mem_Lsp_of_lt hs hi)
    · rw [Lsp, Submodule.span_le]
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have e : emb (hs i) = (if i = k then (-1 : ℝ) else 1) • emb (hs' i) := by
        rw [hemb, smul_smul]; split_ifs <;> norm_num
      rw [e]; exact Submodule.smul_mem _ _ (mem_Lsp_of_lt hs' hi)
  have hproj : ∀ j x, proj hs' j x = proj hs j x := fun j x => by simp only [proj, hLsp]
  have hnorm : ∀ i x, ‖proj hs i ((if i = k then (-1 : ℝ) else 1) • x)‖ = ‖proj hs i x‖ := by
    intro i x
    simp only [proj, map_smul, norm_smul]
    split_ifs <;> simp
  refine ⟨fun i hi => ?_, ?_, fun h hh => ?_, fun j hj h hh hp => ?_⟩
  · by_cases hik : i = k
    · subst hik; rw [hk']
      have := hF.mem i hi
      simp only [Lrel, Set.mem_setOf_eq] at this ⊢
      simp [this]
    · rw [hne i hik]; exact hF.mem i hi
  · have e : (fun i : Fin (n - 1) => emb (hs' i)) =
        fun i : Fin (n - 1) => ((if (i : ℕ) = k then (-1 : ℝˣ) else 1 : ℝˣ) : ℝ) • emb (hs i) := by
      funext i; rw [hemb]; split_ifs <;> simp
    rw [e]
    exact hF.indep.units_smul (fun i => if (i : ℕ) = k then (-1 : ℝˣ) else 1)
  · obtain ⟨c, hc⟩ := hF.span h hh
    refine ⟨fun i => if (i : ℕ) = k then -c i else c i, ?_⟩
    rw [hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : (i : ℕ) = k
    · show c i • hs ↑i = (if (i : ℕ) = k then -c i else c i) • hs' ↑i
      rw [if_pos hik, hik, hk']; simp
    · show c i • hs ↑i = (if (i : ℕ) = k then -c i else c i) • hs' ↑i
      rw [if_neg hik, hne i hik]
  · rw [hproj, hproj, hemb, hnorm]
    rw [hproj] at hp
    exact hF.short j hj h hh hp

end Gen5.Flag
