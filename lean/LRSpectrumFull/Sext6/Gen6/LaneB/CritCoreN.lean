import LRSpectrumFull.Sext6.Gen5.Plane
import LRSpectrumFull.Sext6.Gen5.Sym

/-!
# Lane B, n = 6 port: critical plane core, generic in `n` and the level `N`   (2026-12-10)

`crit_coreN`: on a plane `v = (α W, β)` (`β` in coordinate `p`, `N ∤ W_j` off `p`), a non-lonely `v` (level `1/N`) with
nonzero entries has `|α| = k`, `|β| = N k s`. At `n = 6`, `N = 6`, `W = (1,2,3,4,5)` / `(1,3,4,5,9)` this is the U_A / U_B
plane (values: Stage1 `stageI_A`, `stageI_B`, `thm14_6_A/B`). Gen5's `crit_core` is the case `n = N = 5`, `p = 3`.
-/

namespace Gen5

open Flag

theorem crit_coreN {n : ℕ} (N : ℤ) (hN : 3 ≤ N) (p q : Fin n) (hpq : q ≠ p) (W : Fin n → ℤ)
    (hdiv : ∀ j, j ≠ p → ¬ N ∣ W j) (α β : ℤ) (v : Fin n → ℤ)
    (hv : ∀ j, v j = if j = p then β else α * W j) (hz : ∀ i, v i ≠ 0)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / N ≤ dZ ((v j : ℝ) * t)) :
    ∃ k s : ℤ, 1 ≤ k ∧ 1 ≤ s ∧ |α| = k ∧ |β| = N * k * s := by
  have hα : α ≠ 0 := by intro h; apply hz q; rw [hv, if_neg hpq]; simp [h]
  have hβ : β ≠ 0 := by intro h; apply hz p; rw [hv]; simp [h]
  set g : ℤ := (Int.gcd α β : ℤ) with hg
  have hgpos : 0 < g := by simp only [g]; exact_mod_cast Int.gcd_pos_of_ne_zero_left β hα
  obtain ⟨a', ha'⟩ : (g : ℤ) ∣ α := Int.gcd_dvd_left ..
  obtain ⟨b', hb'⟩ : (g : ℤ) ∣ β := Int.gcd_dvd_right ..
  have hcop : IsCoprime a' b' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_left β hα)
    have e1 : α / g = a' := by rw [ha']; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    have e2 : β / g = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    rw [← hg] at h
    rwa [e1, e2] at h
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hα ha'
  have hb0 : b' ≠ 0 := by rintro rfl; simp at hb'; exact hβ hb'
  have key : |a'| = 1 ∧ N ∣ b' := by
    by_contra hne
    have hcop' : IsCoprime b' |a'| := by
      rcases abs_choice a' with h | h <;> rw [h]
      · exact hcop.symm
      · exact hcop.symm.neg_right
    obtain ⟨t, hta, htv⟩ := plane_lonely (m := n) N b' |a'| hN (by
      have := abs_pos.2 ha0; omega) hcop' hne (fun j => if j = p then 1 else |W j|) (by
        intro j
        by_cases hj : j = p
        · simp only [hj, if_true]; intro h; have := Int.le_of_dvd one_pos h; omega
        · simp only [hj, if_false]; rw [dvd_abs]; exact hdiv j hj)
    apply hNL
    refine ⟨t / g, fun j => ?_⟩
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    by_cases hj : j = p
    · rw [hv, if_pos hj, hb']
      have e : ((g * b' : ℤ) : ℝ) * (t / g) = (b' : ℝ) * t := by push_cast; field_simp
      rw [e]; push_cast at hta; exact_mod_cast hta
    · rw [hv, if_neg hj, ha']
      have h2 := htv j
      simp only [hj, if_false] at h2
      have e : ((g * a' * W j : ℤ) : ℝ) * (t / g) = ((a' * W j : ℤ) : ℝ) * t := by push_cast; field_simp
      rw [e]
      rcases abs_choice (a' * W j) with h | h
      · rw [← abs_mul] at h2; rw [← h]; exact h2
      · rw [← abs_mul] at h2
        generalize a' * W j = x at h h2 ⊢
        have hx : (x : ℝ) = -((|x| : ℤ) : ℝ) := by
          have : x = -|x| := by linarith
          exact_mod_cast this
        rw [hx, neg_mul, dZ_neg]; exact h2
  obtain ⟨h1, ⟨s', hs'⟩⟩ := key
  have hs0 : s' ≠ 0 := by rintro rfl; simp at hs'; exact hb0 hs'
  refine ⟨g, |s'|, by omega, by have := abs_pos.2 hs0; omega, ?_, ?_⟩
  · rw [ha', abs_mul, h1, abs_of_pos hgpos, mul_one]
  · rw [hb', hs', abs_mul, abs_mul, abs_of_pos hgpos, abs_of_pos (show (0:ℤ) < N by omega)]; ring

end Gen5

#print axioms Gen5.crit_coreN
