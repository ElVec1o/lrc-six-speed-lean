import LRSpectrumFull.Sext6.Gen6.LaneB.Fidelity6
import LRSpectrumFull.Sext6.Gen6.LaneB.Spor6Val
import LRSpectrumFull.Sext6.Stage1.SetForm
import LRSpectrumFull.Sext6.Stage1.TentAB

/-!
# Corollary 6.2 of Cordella (arXiv:2609.03444), six runners (2026-12-12)

For a primitive set `v` of six distinct positive integers with `ML v < 1/6` (equivalently not `Lonely6`),
`ML v` is a rational number with odd denominator (reduced denominator, `Rat.den`).
Built from `thm_1_10_uncond`, the Stage I values (`stageI_A/B/C`) and the nine sporadic values (`spor6_val_k`).
-/

namespace Gen6.Cor62

open LRSpectrumFull Gen6L Sext6.Stage1

/-- `p / q` with `q` odd has odd reduced denominator. -/
theorem odd_den_div (p q : ℤ) (hq : Odd q) : Odd (((p : ℚ) / (q : ℚ)).den) := by
  have h1 : ((p : ℚ) / (q : ℚ)) = Rat.divInt p q := by rw [Rat.divInt_eq_div]
  rw [h1]
  have h2 := Rat.den_dvd p q
  have h3 : Odd ((Rat.divInt p q).den : ℤ) := by
    obtain ⟨c, hc⟩ := h2
    rcases Int.even_or_odd ((Rat.divInt p q).den : ℤ) with he | ho
    · exfalso
      have : Even q := by rw [hc]; exact he.mul_right c
      exact (Int.not_even_iff_odd.2 hq) this
    · exact ho
  exact_mod_cast h3

/-- the target: `x` is a rational with odd denominator -/
def OddDenVal (x : ℝ) : Prop := ∃ r : ℚ, x = (r : ℝ) ∧ Odd r.den

theorem oddDenVal_div (p q : ℤ) (hq : Odd q) : OddDenVal ((p : ℝ) / (q : ℝ)) :=
  ⟨(p : ℚ) / (q : ℚ), by push_cast; rfl, odd_den_div p q hq⟩

/-- `(P-1)/(6P)` with `P ≡ ±1 (mod 6)` has odd reduced denominator. -/
theorem oddDen_P (P : ℤ) (hP : 11 ≤ P) (h : P % 6 = 1 ∨ P % 6 = 5) :
    OddDenVal (((P : ℝ) - 1) / (6 * (P : ℝ))) := by
  have hP0 : (P : ℝ) ≠ 0 := by
    have : (11 : ℝ) ≤ P := by exact_mod_cast hP
    linarith
  rcases h with h | h
  · obtain ⟨k, hk⟩ : ∃ k, P = 6 * k + 1 := ⟨P / 6, by omega⟩
    have hq : Odd P := ⟨3 * k, by omega⟩
    have := oddDenVal_div k P hq
    have e : ((P : ℝ) - 1) / (6 * (P : ℝ)) = (k : ℝ) / (P : ℝ) := by
      have hk' : (P : ℝ) = 6 * k + 1 := by exact_mod_cast hk
      field_simp
      rw [hk']; ring
    rwa [e]
  · obtain ⟨k, hk⟩ : ∃ k, P = 6 * k + 5 := ⟨P / 6, by omega⟩
    have hq : Odd (3 * P) := ⟨(9 * k + 7), by omega⟩
    have := oddDenVal_div (3 * k + 2) (3 * P) hq
    have e : ((P : ℝ) - 1) / (6 * (P : ℝ)) = ((3 * k + 2 : ℤ) : ℝ) / ((3 * P : ℤ) : ℝ) := by
      have hk' : (P : ℝ) = 6 * k + 5 := by exact_mod_cast hk
      push_cast
      field_simp
      rw [hk']; ring
    rwa [e]

/-- rewrite: `v = w ∘ σ` gives equal `ML` -/
theorem ML_of_perm (w v : Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6)) (h : ∀ i, v i = w (σ i)) :
    ML v = ML w := by
  have : v = w ∘ σ := funext h
  rw [this, ML_perm6]

theorem oddDen_s (s : ℕ) (hs : 1 ≤ s) :
    OddDenVal ((s : ℝ) / (6 * s + 1)) := by
  have := oddDenVal_div (s : ℤ) (6 * (s : ℤ) + 1) ⟨3 * s, by omega⟩
  simpa using this

theorem oddDen_sporadic (v : Fin 6 → ℤ) (l : List ℕ) (hl : l ∈ Gen6.Fidelity.ygb9)
    (σ : Equiv.Perm (Fin 6)) (h : ∀ i, v i = (fun i => ((l.getD i 0 : ℕ) : ℤ)) (σ i)) :
    OddDenVal (ML v) := by
  have e : ML v = ML (v6 l) := ML_of_perm (v6 l) v σ h
  rw [e]
  simp only [Gen6.Fidelity.ygb9, List.mem_cons, List.not_mem_nil, or_false] at hl
  have hh : ∀ (p q : ℤ), Odd q → ∀ x : ℝ, x = (p : ℝ) / (q : ℝ) → OddDenVal x := by
    intro p q hq x hx; rw [hx]; exact oddDenVal_div p q hq
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [spor6_val_2]; exact hh 2 13 (by decide) _ (by norm_num)
  · rw [spor6_val_9]; exact hh 2 13 (by decide) _ (by norm_num)
  · rw [spor6_val_5]; exact hh 2 13 (by decide) _ (by norm_num)
  · rw [spor6_val_1]; exact hh 3 19 (by decide) _ (by norm_num)
  · rw [spor6_val_7]; exact hh 3 19 (by decide) _ (by norm_num)
  · rw [spor6_val_8]; exact hh 3 19 (by decide) _ (by norm_num)
  · rw [spor6_val_4]; exact hh 4 25 (by decide) _ (by norm_num)
  · rw [spor6_val_3]; exact hh 5 31 (by decide) _ (by norm_num)
  · rw [spor6_val_6]; exact hh 6 37 (by decide) _ (by norm_num)

/-- **Cordella Conjecture 6.2, six runners (CONDITIONAL on the classification direction `hclass`,
which is exactly the forward direction of `thm_1_10_uncond`).** A primitive set of six distinct positive integers that is
not lonely at `1/6` has `ML v` equal to a rational number with odd (reduced) denominator. -/
theorem cor_6_2_odd_den_of_class
    (hclass : ∀ v : Fin 6 → ℤ, (∀ i, 0 < v i) → Function.Injective v → Sext6.Primitive v →
      ML v < 1 / 6 → Gen6.Fidelity.Thm110List v)
    (v : Fin 6 → ℤ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (hprim : Sext6.Primitive v) (hnl : ¬ Lonely6 v) :
    ∃ r : ℚ, ML v = (r : ℝ) ∧ Odd r.den := by
  have hml : ML v < 1 / 6 := (Gen6.Fidelity.notLonely_iff_ML v).1 hnl
  have h110 := hclass v hpos hinj hprim hml
  unfold Gen6.Fidelity.Thm110List at h110
  rcases h110 with ⟨s, hs, σ, hσ⟩ | ⟨s, hs, σ, hσ⟩ | ⟨A, B, hc, h1, h2, h3, h4, h5, h6, hnz, σ, hσ⟩ | ⟨l, hl, σ, hσ⟩
  · have e : ML v = ML (vA s) := ML_of_perm (vA s) v σ hσ
    rw [e, stageI_A s hs]; exact oddDen_s s hs
  · have e : ML v = ML (vB s) := ML_of_perm (vB s) v σ hσ
    rw [e]
    rcases Nat.lt_or_ge s 2 with h | h
    · have : s = 1 := by omega
      subst this
      rw [(stageI_B).2]
      have := oddDenVal_div 2 13 (by decide)
      simpa using this
    · rw [(stageI_B).1 s h]; exact oddDen_s s hs
  · have hnz' : ∀ i, Sext6.Stage1.wv A B i ≠ 0 := by
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hnz
      intro i; fin_cases i <;> assumption
    have hadm : Adm A B := ⟨h1, h2, h3, h4, h5, h6⟩
    have hσ' : ∀ j, v (σ.symm j) = |Sext6.Stage1.wv A B j| := by
      intro j
      have := hσ (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      fin_cases j <;> rfl
    obtain ⟨-, hP⟩ := stageI_C_set v A B hc hnz' σ.symm hσ'
    obtain ⟨h11, hmod, hval⟩ := hP hadm
    rw [hval]
    exact oddDen_P _ h11 hmod
  · exact oddDen_sporadic v l hl σ hσ

end Gen6.Cor62

#print axioms Gen6.Cor62.cor_6_2_odd_den_of_class
