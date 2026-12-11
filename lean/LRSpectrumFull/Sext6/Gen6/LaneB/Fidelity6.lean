import LRSpectrumFull.Sext6.Gen6.LaneB.RepStep6
import LRSpectrumFull.Delta2Boundary
import LRSpectrumFull.Sext6.Statement

/-!
# Gen6 fidelity: the classification in plain terms (2026-12-10)

Paper: Yi-Gill-Kim-Bu arXiv 2610.40694v3, Theorem 1.10 (= Cordella Thm 6.1 + Conj 6.2 made explicit):
a primitive set of six distinct positive integers has `ML < 1/6` iff it is
(a) `{1,2,3,4,5,6s}`, (b) `{1,3,4,5,9,6s}` (`s ≥ 1`), (c) `{|A|,|B|,|A+B|,|2A+B|,|3A+B|,|3A+2B|}` with `A, B`
coprime, all entries nonzero, `6` dividing none of `A-B, 2A-B, A-2B, A-3B, 2A-3B, A-4B`, or (d) one of nine sets.

Here: `Fin 6 → ℤ` with nonzero entries of distinct absolute value (no primitivity: non-primitive vectors are
covered by the multiplier `k`), "not lonely at 1/6" (`∀ t, ∃ i, ‖v_i t‖ < 1/6`), and the exceptional set spelled
out with the paper's nine sets in the paper's order. `excPlain_iff` and `notLonely_iff` show these are the
definitions used by `gen6_final`.
-/

namespace Gen6.Fidelity

open Gen6 Gen6L LRSpectrumFull

/-- YGB Theorem 1.10 (d), in the paper's order -/
def ygb9 : List (List ℕ) :=
  [[1,2,5,6,7,8], [2,5,6,8,10,11], [1,4,5,6,7,22], [1,2,3,5,8,18], [2,3,5,6,8,11], [2,5,6,7,8,11],
   [1,3,4,5,18,46], [1,3,4,5,7,24], [1,4,5,6,7,33]]

theorem spor6_perm : spor6.Perm ygb9 := by decide

/-- `|v|` is `k ≥ 1` times a reordering of `w` -/
def MulPerm (w v : Fin 6 → ℤ) : Prop := ∃ k : ℤ, 1 ≤ k ∧ ∃ σ : Equiv.Perm (Fin 6), ∀ i, |v i| = k * w (σ i)

def ExcPlain (v : Fin 6 → ℤ) : Prop :=
  (∃ s : ℕ, 1 ≤ s ∧ MulPerm ![1, 2, 3, 4, 5, 6 * (s : ℤ)] v) ∨
  (∃ s : ℕ, 1 ≤ s ∧ MulPerm ![1, 3, 4, 5, 9, 6 * (s : ℤ)] v) ∨
  (∃ A B : ℤ, IsCoprime A B ∧
    ¬ (6 : ℤ) ∣ A - B ∧ ¬ (6 : ℤ) ∣ 2 * A - B ∧ ¬ (6 : ℤ) ∣ A - 2 * B ∧ ¬ (6 : ℤ) ∣ A - 3 * B ∧
    ¬ (6 : ℤ) ∣ 2 * A - 3 * B ∧ ¬ (6 : ℤ) ∣ A - 4 * B ∧
    (A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧ 3 * A + 2 * B ≠ 0) ∧
    MulPerm ![|A|, |B|, |A + B|, |2 * A + B|, |3 * A + B|, |3 * A + 2 * B|] v) ∨
  (∃ l ∈ ygb9, MulPerm (fun i => ((l.getD i 0 : ℕ) : ℤ)) v)

theorem excPlain_iff (v : Fin 6 → ℤ) : ExcPlain v ↔ Exc6 v := by
  have hw : ∀ (A B : ℤ) (i : Fin 6), |Sext6.Stage1.wv A B i| =
      ![|A|, |B|, |A + B|, |2 * A + B|, |3 * A + B|, |3 * A + 2 * B|] i := by
    intro A B i; fin_cases i <;> rfl
  have hnz : ∀ A B : ℤ, (∀ i, Sext6.Stage1.wv A B i ≠ 0) ↔
      (A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧ 3 * A + 2 * B ≠ 0) := by
    intro A B
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i; fin_cases i <;> assumption
  have hsp : ∀ P : List ℕ → Prop, (∃ l ∈ spor6, P l) ↔ (∃ l ∈ ygb9, P l) := by
    intro P; constructor
    · rintro ⟨l, hl, h⟩; exact ⟨l, spor6_perm.mem_iff.1 hl, h⟩
    · rintro ⟨l, hl, h⟩; exact ⟨l, spor6_perm.mem_iff.2 hl, h⟩
  unfold ExcPlain Exc6
  simp only [MulPerm, ExcAbs6, hsp, v6, Sext6.Stage1.vA, Sext6.Stage1.vB, Sext6.Stage1.Adm, hw, hnz]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | h)
    · exact Or.inr (Or.inl ⟨s, hs, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨s, hs, Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨A, B, h1, ⟨h2, h3, h4, h5, h6, h7⟩, h8, h9⟩)
    · exact Or.inl h
  · rintro (h | ⟨s, hs, h | h⟩ | ⟨A, B, h1, ⟨h2, h3, h4, h5, h6, h7⟩, h8, h9⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr (Or.inl ⟨s, hs, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩))

/-- "not lonely": at every time some runner is within distance `< 1/6` of an integer -/
theorem notLonely_iff (v : Fin 6 → ℤ) :
    ¬ Lonely6 v ↔ ∀ t : ℝ, ∃ i, nearestIntDist ((v i : ℝ) * t) < 1 / 6 := by
  unfold Lonely6; push_neg; rfl

/-- **Six-speed classification, plain form**, conditional on the certificate run (`Checked6`) and on
lane A's `HTopNode` (HRepStep and HKid are lane B theorems). -/
theorem six_speed_plain (hC : Checked6 kidExtra6) (hTop : ∀ repH, Gen6.Cov.HTopNode repH)
    (v : Fin 6 → ℤ) (hnz : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → |v i| ≠ |v j|) :
    (∀ t : ℝ, ∃ i, nearestIntDist ((v i : ℝ) * t) < 1 / 6) ↔ ExcPlain v := by
  have hv : Adm6 v := ⟨hnz, fun i j hij h => hd i j hij (by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h])⟩
  rw [← notLonely_iff, excPlain_iff]
  exact Gen6.Cov.gen6_of_checked hC hTop Gen6.LB.hRepStep6 Gen6.LB.hKid6 v hv

/-- **ML link**: not lonely at `1/6` iff `ML v < 1/6` (the sup is attained). -/
theorem notLonely_iff_ML (v : Fin 6 → ℤ) : ¬ Lonely6 v ↔ ML v < 1 / 6 := by
  constructor
  · intro h
    by_contra hge; push_neg at hge
    obtain ⟨t, -, ht⟩ := exists_gap_eq_ML (k := 5) v
    exact h ⟨t, fun i => le_trans (by rw [ht]; exact hge) (gap_le v t i)⟩
  · exact not_lonely6_of_ML v

/-- `v` is a reordering of `w` (no multiplier, no signs) -/
def IsPerm (w v : Fin 6 → ℤ) : Prop := ∃ σ : Equiv.Perm (Fin 6), ∀ i, v i = w (σ i)

theorem mulPerm_prim (w v : Fin 6 → ℤ) (hpos : ∀ i, 0 < v i) (hprim : Sext6.Primitive v) :
    MulPerm w v ↔ IsPerm w v := by
  constructor
  · rintro ⟨k, hk, σ, h⟩
    have hdk : ∀ i, (k.toNat : ℤ) ∣ v i := fun i => by
      rw [Int.toNat_of_nonneg (by omega)]
      have := h i; rw [abs_of_pos (hpos i)] at this
      exact ⟨_, this⟩
    have h1 := hprim _ hdk
    have hk1 : k = 1 := by omega
    refine ⟨σ, fun i => ?_⟩
    have := h i; rw [abs_of_pos (hpos i), hk1, one_mul] at this; exact this
  · rintro ⟨σ, h⟩
    exact ⟨1, le_rfl, σ, fun i => by rw [abs_of_pos (hpos i), one_mul, h]⟩

/-- YGB v3 Theorem 1.10, list form (`k = 1`, reorderings only) -/
def Thm110List (v : Fin 6 → ℤ) : Prop :=
  (∃ s : ℕ, 1 ≤ s ∧ IsPerm ![1, 2, 3, 4, 5, 6 * (s : ℤ)] v) ∨
  (∃ s : ℕ, 1 ≤ s ∧ IsPerm ![1, 3, 4, 5, 9, 6 * (s : ℤ)] v) ∨
  (∃ A B : ℤ, IsCoprime A B ∧
    ¬ (6 : ℤ) ∣ A - B ∧ ¬ (6 : ℤ) ∣ 2 * A - B ∧ ¬ (6 : ℤ) ∣ A - 2 * B ∧ ¬ (6 : ℤ) ∣ A - 3 * B ∧
    ¬ (6 : ℤ) ∣ 2 * A - 3 * B ∧ ¬ (6 : ℤ) ∣ A - 4 * B ∧
    (A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧ 3 * A + 2 * B ≠ 0) ∧
    IsPerm ![|A|, |B|, |A + B|, |2 * A + B|, |3 * A + B|, |3 * A + 2 * B|] v) ∨
  (∃ l ∈ ygb9, IsPerm (fun i => ((l.getD i 0 : ℕ) : ℤ)) v)

theorem excPlain_prim (v : Fin 6 → ℤ) (hpos : ∀ i, 0 < v i) (hprim : Sext6.Primitive v) :
    ExcPlain v ↔ Thm110List v := by
  unfold ExcPlain Thm110List
  simp only [mulPerm_prim _ v hpos hprim]

/-- **YGB v3 Theorem 1.10 (classification part), exact form**: a primitive vector of six distinct positive
integers has `ML < 1/6` iff it is a reordering of one of (a)–(d). Conditional on `Checked6` and `HTopNode`. -/
theorem thm_1_10 (hC : Checked6 kidExtra6) (hTop : ∀ repH, Gen6.Cov.HTopNode repH)
    (v : Fin 6 → ℤ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v) (hprim : Sext6.Primitive v) :
    ML v < 1 / 6 ↔ Thm110List v := by
  have hd : ∀ i j, i ≠ j → |v i| ≠ |v j| := fun i j hij h => hij (hinj (by
    rwa [abs_of_pos (hpos i), abs_of_pos (hpos j)] at h))
  rw [← notLonely_iff_ML, notLonely_iff, ← excPlain_prim v hpos hprim]
  exact six_speed_plain hC hTop v (fun i => (hpos i).ne') hd

end Gen6.Fidelity

#print axioms Gen6.Fidelity.excPlain_iff
#print axioms Gen6.Fidelity.notLonely_iff
#print axioms Gen6.Fidelity.six_speed_plain
#print axioms Gen6.Fidelity.notLonely_iff_ML
#print axioms Gen6.Fidelity.excPlain_prim
#print axioms Gen6.Fidelity.thm_1_10
