import LRSpectrumFull.Sext6.Gen5.Nadm

/-!
# Gen5 lane B: the line of a leaf and the line-to-vector transfer   (2026-12-10)

* `lonely_of_mul`, `adm_of_mul` — if `v = λ w` (real `λ ≠ 0`), loneliness of `w` gives loneliness of `v` and
  admissibility of `v` gives admissibility of `w` (statements in the exact shape of `Hyp.Lonely5`/`Hyp.Adm5`).
* `leaf_line` (`n = 5`) — for a child `M` of a certified rep (passing `mOK`; leaves use `mOK R L.M`), with
  `bp = M b`, a non-zero `v` with a flag through the rep and the child is a nonzero real multiple of
  `lineVec bp c₁ c₂` for a normalised integer pair `(c₁, c₂) = ±(bp h₄)`.
-/

namespace Gen5

open Matrix RealInnerProductSpace

theorem lonely_of_mul (v w : Fin 5 → ℤ) (lam : ℝ) (hl : lam ≠ 0) (h : ∀ j, (v j : ℝ) = lam * w j)
    (hw : ∃ t : ℝ, ∀ i, (1 : ℝ) / 5 ≤ min (Int.fract ((w i : ℝ) * t)) (1 - Int.fract ((w i : ℝ) * t))) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 5 ≤ min (Int.fract ((v i : ℝ) * t)) (1 - Int.fract ((v i : ℝ) * t)) := by
  obtain ⟨t, ht⟩ := hw
  refine ⟨t / lam, fun i => ?_⟩
  have e : (v i : ℝ) * (t / lam) = (w i : ℝ) * t := by rw [h i]; field_simp
  rw [e]; exact ht i

theorem adm_of_mul (v w : Fin 5 → ℤ) (lam : ℝ) (h : ∀ j, (v j : ℝ) = lam * w j)
    (hv : (∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → (v i).natAbs ≠ (v j).natAbs) :
    (∀ i, w i ≠ 0) ∧ ∀ i j, i ≠ j → (w i).natAbs ≠ (w j).natAbs := by
  refine ⟨fun i h0 => hv.1 i (by have := h i; rw [h0] at this; simp at this; exact_mod_cast this),
    fun i j hij he => hv.2 i j hij ?_⟩
  have ha : |(w i : ℝ)| = |(w j : ℝ)| := by
    rw [Int.cast_abs.symm, Int.cast_abs.symm, Int.abs_eq_natAbs, Int.abs_eq_natAbs, he]
  have hb : |(v i : ℝ)| = |(v j : ℝ)| := by rw [h i, h j, abs_mul, abs_mul, ha]
  have : |v i| = |v j| := by exact_mod_cast hb
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem lineVec_getD (bp : List (List Int)) (c1 c2 : Int) (j : Fin 5) :
    (lineVec bp c1 c2).getD j 0 = -c2 * M2 bp 0 j + c1 * M2 bp 1 j := by
  have hj : (j : Nat) < 5 := j.2
  simp [lineVec, M2, hj]

/-- **The line of a leaf.** -/
theorem leaf_line (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) (M : List (List Int))
    (hM : mOK R M [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]
      (quad R.adj [(M3 R.b *ᵥ hs 2) 0, (M3 R.b *ᵥ hs 2) 1, (M3 R.b *ᵥ hs 2) 2]) = true) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      (0 < s * (M2 (M.map fun r => vecMat r R.b) *ᵥ hs 3) 0 ∨
        ((M2 (M.map fun r => vecMat r R.b) *ᵥ hs 3) 0 = 0 ∧ 0 < s * (M2 (M.map fun r => vecMat r R.b) *ᵥ hs 3) 1)) ∧
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ j : Fin 5, (v j : ℝ) = lam * ((lineVec (M.map fun r => vecMat r R.b)
        (s * (M2 (M.map fun r => vecMat r R.b) *ᵥ hs 3) 0) (s * (M2 (M.map fun r => vecMat r R.b) *ᵥ hs 3) 1)).getD j 0 : ℤ) := by
  obtain ⟨-, hG, horth⟩ := child_rows R hR v hs hF h0 h1 M hM
  set bp := M.map fun r => vecMat r R.b
  set U := M2 bp
  have hin : ∀ i, ⟪Flag.tl ((U.map (Int.cast : ℤ → ℝ)) i), Flag.emb (hs (2 + 1))⟫ = (((U *ᵥ hs 3) i : ℤ) : ℝ) := by
    intro i
    rw [Flag.emb_eq, Flag.inner_tl]
    simp [mulVec, dotProduct]
  obtain ⟨hne, lam, hlam⟩ := Flag.vec_on_line v hs hF 2 (by norm_num) (by norm_num) _ hG horth
  rw [hin, hin] at hne hlam
  set c1 := (U *ᵥ hs 3) 0
  set c2 := (U *ᵥ hs 3) 1
  have hne' : c1 ≠ 0 ∨ c2 ≠ 0 := by
    rcases hne with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  -- choose the sign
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
  · rw [hlam j, lineVec_getD]
    simp only [map_apply]
    push_cast
    have : (s : ℝ) * s = 1 := hss
    linear_combination (lam * (-(c2 : ℝ) * (U 0 j : ℝ) + (c1 : ℝ) * (U 1 j))) * (-this)

end Gen5

#print axioms Gen5.lonely_of_mul
#print axioms Gen5.adm_of_mul
#print axioms Gen5.leaf_line
