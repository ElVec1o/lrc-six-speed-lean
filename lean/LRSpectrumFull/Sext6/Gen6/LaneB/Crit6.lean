import LRSpectrumFull.Sext6.Gen6.LaneB.Exc6
import LRSpectrumFull.Sext6.Gen6.LaneB.CritCoreN
import LRSpectrumFull.Delta2Boundary

/-!
# Lane B, n = 6: the three critical subtori U_A, U_B, U_C ⇒ `Exc6`   (2026-12-10)

Input (lane C's per-child certificate, `crit6.rs`): a signed permutation `(σ, ε)` and the template rows `T_X`
with `ε_i v_{σ i} = a₀ T_X⁰_i + a₁ T_X¹_i` (real `a`, which absorbs the GL₂(ℤ) factor `U`).
* U_A, U_B: `crit_coreN` (n = N = 6, free coordinate 5) gives `|ε v_σ| = k (V, 6 s)`.
* U_C: `ε v_σ = wv A B` with integers `A, B`; `stageI_C` on `(A, B)/gcd` gives `Adm`.
Output: `Exc6 v` for non-lonely `v` with nonzero entries.
-/

namespace Gen6L

open LRSpectrumFull LRSpectrumFull.Sext6.Stage1

def TA0 : Fin 6 → ℤ := ![1, 2, 3, 4, 5, 0]
def TB0 : Fin 6 → ℤ := ![1, 3, 4, 5, 9, 0]
def TE : Fin 6 → ℤ := ![0, 0, 0, 0, 0, 1]
def TC0 : Fin 6 → ℤ := ![1, 0, 1, 2, 3, 3]
def TC1 : Fin 6 → ℤ := ![0, 1, 1, 1, 1, 2]

theorem ML_lt_of_not_lonely6 (v : Fin 6 → ℤ) (h : ¬ Lonely6 v) : ML v < 1 / 6 := by
  obtain ⟨t, -, ht⟩ := exists_gap_eq_ML v
  by_contra hge
  push_neg at hge
  exact h ⟨t, fun i => le_trans (ht ▸ hge) (gap_le v t i)⟩

/-- the signed-permuted vector -/
def sp (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) : Fin 6 → ℤ := fun i => ε i * v (σ i)

theorem abs_sp (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i) :
    |sp v σ ε i| = |v (σ i)| := by
  rcases hε i with h | h <;> simp [sp, h, abs_neg]

theorem lonely_sp (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h : Lonely6 (sp v σ ε)) : Lonely6 v := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun j => ?_⟩
  have := ht (σ.symm j)
  simp only [sp, Equiv.apply_symm_apply] at this
  rcases hε (σ.symm j) with e | e <;> rw [e] at this
  · simpa using this
  · push_cast at this; rwa [neg_one_mul, neg_mul, nearestIntDist_neg] at this

theorem exc_sp (v w : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h : ExcAbs6 w (sp v σ ε)) : ExcAbs6 w v := by
  obtain ⟨k, hk, τ, hτ⟩ := h
  refine ⟨k, hk, σ.symm.trans τ, fun j => ?_⟩
  have := hτ (σ.symm j)
  rw [abs_sp v σ ε hε, Equiv.apply_symm_apply] at this
  simpa using this

theorem nd_eq_dZ (x : ℝ) : nearestIntDist x = Gen5.Flag.dZ x := rfl

/-- U_A / U_B core: `v' = α (V,0) + β e₆` -/
theorem critAB (V : Fin 6 → ℤ) (hV0 : V 0 = 1) (hV5 : V 5 = 0) (hdiv : ∀ j, j ≠ 5 → ¬ (6 : ℤ) ∣ V j)
    (u : Fin 6 → ℤ) (a0 a1 : ℝ) (hu : ∀ i, (u i : ℝ) = a0 * V i + a1 * TE i) (hz : ∀ i, u i ≠ 0)
    (hNL : ¬ Lonely6 u) : ∃ k s : ℤ, 1 ≤ k ∧ 1 ≤ s ∧ ∀ i, |u i| = k * |Function.update V 5 (6 * s) i| := by
  have e0 := hu 0
  simp only [hV0, TE, Matrix.cons_val_zero, Int.cast_zero, mul_zero, add_zero, Int.cast_one, mul_one] at e0
  have hv : ∀ j, u j = if j = 5 then u 5 else u 0 * V j := by
    intro j
    by_cases hj : j = 5
    · simp [hj]
    · rw [if_neg hj]
      have := hu j
      have hTE : TE j = 0 := by fin_cases j <;> simp_all [TE]
      rw [hTE, Int.cast_zero, mul_zero, add_zero, ← e0] at this
      exact_mod_cast this
  obtain ⟨k, s, hk, hs, hα, hβ⟩ := Gen5.crit_coreN (n := 6) 6 (by norm_num) 5 0 (by decide) V hdiv (u 0) (u 5) u hv hz
    (fun ⟨t, ht⟩ => hNL ⟨t, fun j => by have h := ht j; rw [nd_eq_dZ]; norm_num at h ⊢; exact h⟩)
  refine ⟨k, s, hk, hs, fun i => ?_⟩
  by_cases hi : i = 5
  · subst hi; simp only [Function.update_self]; rw [hβ, abs_of_pos (by omega)]; ring
  · rw [Function.update_of_ne hi, hv i, if_neg hi, abs_mul, hα]

theorem update_vA (s : ℤ) (hs : 1 ≤ s) : (fun i => |Function.update TA0 5 (6 * s) i|) = vA s.toNat := by
  funext i; fin_cases i <;> simp [TA0, vA, Int.toNat_of_nonneg (show 0 ≤ s by omega)] <;> omega

theorem update_vB (s : ℤ) (hs : 1 ≤ s) : (fun i => |Function.update TB0 5 (6 * s) i|) = vB s.toNat := by
  funext i; fin_cases i <;> simp [TB0, vB, Int.toNat_of_nonneg (show 0 ≤ s by omega)] <;> omega

/-- **U_A critical child ⇒ `Exc6`.** -/
theorem crit6_A (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (a0 a1 : ℝ) (hrow : ∀ i, ((sp v σ ε i : ℤ) : ℝ) = a0 * TA0 i + a1 * TE i) (hz : ∀ i, v i ≠ 0)
    (hNL : ¬ Lonely6 v) : Exc6 v := by
  have hz' : ∀ i, sp v σ ε i ≠ 0 := fun i h => hz (σ i) (by rw [← abs_eq_zero, ← abs_sp v σ ε hε, h, abs_zero])
  obtain ⟨k, s, hk, hs, h⟩ := critAB TA0 rfl rfl (by decide) _ a0 a1 hrow hz' (fun hl => hNL (lonely_sp v σ ε hε hl))
  refine Or.inr (Or.inl ⟨s.toNat, by omega, Or.inl (exc_sp v _ σ ε hε ⟨k, hk, Equiv.refl _, fun i => ?_⟩)⟩)
  rw [h i, ← update_vA s hs]; rfl

/-- **U_B critical child ⇒ `Exc6`.** -/
theorem crit6_B (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (a0 a1 : ℝ) (hrow : ∀ i, ((sp v σ ε i : ℤ) : ℝ) = a0 * TB0 i + a1 * TE i) (hz : ∀ i, v i ≠ 0)
    (hNL : ¬ Lonely6 v) : Exc6 v := by
  have hz' : ∀ i, sp v σ ε i ≠ 0 := fun i h => hz (σ i) (by rw [← abs_eq_zero, ← abs_sp v σ ε hε, h, abs_zero])
  obtain ⟨k, s, hk, hs, h⟩ := critAB TB0 rfl rfl (by decide) _ a0 a1 hrow hz' (fun hl => hNL (lonely_sp v σ ε hε hl))
  refine Or.inr (Or.inl ⟨s.toNat, by omega, Or.inr (exc_sp v _ σ ε hε ⟨k, hk, Equiv.refl _, fun i => ?_⟩)⟩)
  rw [h i, ← update_vB s hs]; rfl

theorem wv_smul (g A B : ℤ) : wv (g * A) (g * B) = fun i => g * wv A B i := by
  funext i; fin_cases i <;> simp [wv] <;> ring

/-- **U_C critical child ⇒ `Exc6`.** -/
theorem crit6_C (v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (a0 a1 : ℝ) (hrow : ∀ i, ((sp v σ ε i : ℤ) : ℝ) = a0 * TC0 i + a1 * TC1 i) (hz : ∀ i, v i ≠ 0)
    (hNL : ¬ Lonely6 v) : Exc6 v := by
  have hz' : ∀ i, sp v σ ε i ≠ 0 := fun i h => hz (σ i) (by rw [← abs_eq_zero, ← abs_sp v σ ε hε, h, abs_zero])
  have hNL' : ¬ Lonely6 (sp v σ ε) := fun hl => hNL (lonely_sp v σ ε hε hl)
  set u := sp v σ ε with hu_def
  have ha0 : a0 = (u 0 : ℝ) := by have := hrow 0; simp [TC0, TC1] at this; linarith
  have ha1 : a1 = (u 1 : ℝ) := by have := hrow 1; simp [TC0, TC1] at this; linarith
  have hu : u = wv (u 0) (u 1) := by
    funext i
    have h := hrow i
    rw [ha0, ha1] at h
    have : ((u i : ℤ) : ℝ) = ((wv (u 0) (u 1) i : ℤ) : ℝ) := by
      rw [h]; fin_cases i <;> simp [TC0, TC1, wv] <;> ring
    exact_mod_cast this
  -- reduce to coprime
  have hA : u 0 ≠ 0 := hz' 0
  set g : ℤ := (Int.gcd (u 0) (u 1) : ℤ)
  have hgpos : 0 < g := by simp only [g]; exact_mod_cast Int.gcd_pos_of_ne_zero_left (u 1) hA
  obtain ⟨A, hA'⟩ : g ∣ u 0 := Int.gcd_dvd_left ..
  obtain ⟨B, hB'⟩ : g ∣ u 1 := Int.gcd_dvd_right ..
  have hcop : IsCoprime A B := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_left (u 1) hA)
    have e1 : u 0 / g = A := by rw [hA']; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    have e2 : u 1 / g = B := by rw [hB']; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    rwa [e1, e2] at h
  have hug : u = fun i => g * wv A B i := by rw [hu, hA', hB', wv_smul]
  have hzw : ∀ i, wv A B i ≠ 0 := fun i h => hz' i (by rw [hug]; simp [h])
  have hML : ML (wv A B) < 1 / 6 := by
    have := ML_lt_of_not_lonely6 u hNL'
    rwa [hug, ML_smul_pos g (by omega)] at this
  have hadm : Adm A B := ((stageI_C A B hcop hzw).1).1 hML
  refine Or.inr (Or.inr ⟨A, B, hcop, hadm, hzw, exc_sp v _ σ ε hε ⟨g, by omega, Equiv.refl _, fun i => ?_⟩⟩)
  show |u i| = g * |wv A B i|
  rw [hug]; simp only; rw [abs_mul, abs_of_pos hgpos]

end Gen6L

#print axioms Gen6L.crit6_A
#print axioms Gen6L.crit6_B
#print axioms Gen6L.crit6_C
