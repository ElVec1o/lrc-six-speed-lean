/-
# Six-speed Stage I: final assembly (YGB Theorem 14.8 / Cordella Theorem 5.3), generated

* `box_check`: `P ≥ 11` on the finite box `|A| ≤ 20`, `|B| ≤ 30` (kernel `decide`), and `Prow_bound`:
  `P ≤ 10` forces `(A,B)` into that box (four linear inequalities, `omega`);
* `sixth_j`: if 6 divides `N_j` then `ML ≥ 1/6` (the vertex lemma at `ε = 0`);
* `stageI_C`: the statement of `Statement.lean`.
-/
import LRSpectrumFull.Sext6.Stage1.Value
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Coprime.Lemmas

namespace LRSpectrumFull
namespace Sext6
namespace Stage1

/-- The six classes of Table 2. -/
def poscl (A B : ℤ) : Prop :=
  (A % 6 = 0 ∧ B % 6 = 1) ∨ (A % 6 = 1 ∧ B % 6 = 0) ∨ (A % 6 = 1 ∧ B % 6 = 3) ∨ (A % 6 = 1 ∧ B % 6 = 4) ∨ (A % 6 = 1 ∧ B % 6 = 5) ∨ (A % 6 = 2 ∧ B % 6 = 3)

instance (A B : ℤ) : Decidable (Adm A B) := by unfold Adm; infer_instance
instance (A B : ℤ) : Decidable (poscl A B) := by unfold poscl; infer_instance

theorem Prow_bound (A B : ℤ) (hpos : poscl A B) (h : Prow A B ≤ 10) :
    -20 ≤ A ∧ A ≤ 20 ∧ -30 ≤ B ∧ B ≤ 30 := by
  rcases hpos with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have e : Prow A B = Pmax (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B) := by simp [Prow, hA, hB]
    have h1 := Pmax_ge1 (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B)
    have h2 := Pmax_ge2 (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B)
    have h3 := Pmax_ge3 (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B)
    have h4 := Pmax_ge4 (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B)
    omega
  · have e : Prow A B = Pmax (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B) := by simp [Prow, hA, hB]
    have h1 := Pmax_ge1 (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B)
    have h2 := Pmax_ge2 (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B)
    have h3 := Pmax_ge3 (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B)
    have h4 := Pmax_ge4 (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B)
    omega
  · have e : Prow A B = Pmax (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B) := by simp [Prow, hA, hB]
    have h1 := Pmax_ge1 (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B)
    have h2 := Pmax_ge2 (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B)
    have h3 := Pmax_ge3 (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B)
    have h4 := Pmax_ge4 (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B)
    omega
  · have e : Prow A B = Pmax (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B) := by simp [Prow, hA, hB]
    have h1 := Pmax_ge1 (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B)
    have h2 := Pmax_ge2 (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B)
    have h3 := Pmax_ge3 (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B)
    have h4 := Pmax_ge4 (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B)
    omega
  · have e : Prow A B = Pmax (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B) := by simp [Prow, hA, hB]
    have h1 := Pmax_ge1 (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B)
    have h2 := Pmax_ge2 (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B)
    have h3 := Pmax_ge3 (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B)
    have h4 := Pmax_ge4 (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B)
    omega
  · have e : Prow A B = Pmax (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B) := by simp [Prow, hA, hB]
    have h1 := Pmax_ge1 (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B)
    have h2 := Pmax_ge2 (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B)
    have h3 := Pmax_ge3 (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B)
    have h4 := Pmax_ge4 (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B)
    omega

set_option maxRecDepth 100000 in
theorem box_check : ∀ A ∈ Finset.Icc (-20 : ℤ) 20, ∀ B ∈ Finset.Icc (-30 : ℤ) 30,
    (Int.gcd A B = 1 ∧ A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧
      3 * A + 2 * B ≠ 0 ∧ Adm A B ∧ poscl A B) → 11 ≤ Prow A B := by
  decide +kernel

theorem value_pos (A B : ℤ) (hg : Int.gcd A B = 1)
    (hn : A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧ 3 * A + 2 * B ≠ 0)
    (hadm : Adm A B) (hpos : poscl A B) :
    11 ≤ Prow A B ∧ (Prow A B % 6 = 1 ∨ Prow A B % 6 = 5) ∧
      ML (wv A B) = ((Prow A B : ℝ) - 1) / (6 * (Prow A B : ℝ)) := by
  have hc : IsCoprime A B := Int.isCoprime_iff_gcd_eq_one.2 hg
  have h11 : 11 ≤ Prow A B := by
    by_contra h
    rw [not_le] at h
    obtain ⟨a1, a2, b1, b2⟩ := Prow_bound A B hpos (by omega)
    have := box_check A (Finset.mem_Icc.2 ⟨a1, a2⟩) B (Finset.mem_Icc.2 ⟨b1, b2⟩)
      ⟨hg, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2, hadm, hpos⟩
    omega
  refine ⟨h11, ?_, ?_⟩
  · unfold poscl at hpos
    rcases hpos with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have e : Prow A B = Pmax (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B) := by simp [Prow, hA, hB]
      rw [e]
      rcases Pmax_choice (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B) with h | h | h | h <;> rw [h] <;> omega
    · have e : Prow A B = Pmax (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B) := by simp [Prow, hA, hB]
      rw [e]
      rcases Pmax_choice (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B) with h | h | h | h <;> rw [h] <;> omega
    · have e : Prow A B = Pmax (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B) := by simp [Prow, hA, hB]
      rw [e]
      rcases Pmax_choice (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B) with h | h | h | h <;> rw [h] <;> omega
    · have e : Prow A B = Pmax (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B) := by simp [Prow, hA, hB]
      rw [e]
      rcases Pmax_choice (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B) with h | h | h | h <;> rw [h] <;> omega
    · have e : Prow A B = Pmax (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B) := by simp [Prow, hA, hB]
      rw [e]
      rcases Pmax_choice (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B) with h | h | h | h <;> rw [h] <;> omega
    · have e : Prow A B = Pmax (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B) := by simp [Prow, hA, hB]
      rw [e]
      rcases Pmax_choice (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B) with h | h | h | h <;> rw [h] <;> omega
  · unfold poscl at hpos
    rcases hpos with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact cls01_value A B hc hA hB (by omega)
    · exact cls10_value A B hc hA hB (by omega)
    · exact cls13_value A B hc hA hB (by omega)
    · exact cls14_value A B hc hA hB (by omega)
    · exact cls15_value A B hc hA hB (by omega)
    · exact cls23_value A B hc hA hB (by omega)

theorem sixth1 (A B : ℤ) (hc : IsCoprime A B) (h : (6 : ℤ) ∣ -1 * A + 1 * B) :
    (1 / 6 : ℝ) ≤ ML (wv A B) := by
  obtain ⟨K, hK⟩ := h
  have hK' : (-1 : ℝ) * A + (1 : ℝ) * B = 6 * K := by exact_mod_cast hK
  have := lb_witness A B hc ((1/6 : ℝ) + 0 * (-1 : ℝ)) ((1/6 : ℝ) + 0 * (-1 : ℝ)) (1 / 6 - 0) K (by linarith)
    (vtx1_1 0 le_rfl (by norm_num))
  linarith

theorem sixth2 (A B : ℤ) (hc : IsCoprime A B) (h : (6 : ℤ) ∣ -2 * A + 1 * B) :
    (1 / 6 : ℝ) ≤ ML (wv A B) := by
  obtain ⟨K, hK⟩ := h
  have hK' : (-2 : ℝ) * A + (1 : ℝ) * B = 6 * K := by exact_mod_cast hK
  have := lb_witness A B hc ((1/6 : ℝ) + 0 * (-1 : ℝ)) ((1/3 : ℝ) + 0 * (1 : ℝ)) (1 / 6 - 0) K (by linarith)
    (vtx2_1 0 le_rfl (by norm_num))
  linarith

theorem sixth3 (A B : ℤ) (hc : IsCoprime A B) (h : (6 : ℤ) ∣ -1 * A + 2 * B) :
    (1 / 6 : ℝ) ≤ ML (wv A B) := by
  obtain ⟨K, hK⟩ := h
  have hK' : (-1 : ℝ) * A + (2 : ℝ) * B = 6 * K := by exact_mod_cast hK
  have := lb_witness A B hc ((1/3 : ℝ) + 0 * (-2 : ℝ)) ((1/6 : ℝ) + 0 * (5 : ℝ)) (1 / 6 - 0) K (by linarith)
    (vtx3_1 0 le_rfl (by norm_num))
  linarith

theorem sixth4 (A B : ℤ) (hc : IsCoprime A B) (h : (6 : ℤ) ∣ -1 * A + 3 * B) :
    (1 / 6 : ℝ) ≤ ML (wv A B) := by
  obtain ⟨K, hK⟩ := h
  have hK' : (-1 : ℝ) * A + (3 : ℝ) * B = 6 * K := by exact_mod_cast hK
  have := lb_witness A B hc ((1/2 : ℝ) + 0 * (-3 : ℝ)) ((1/6 : ℝ) + 0 * (5 : ℝ)) (1 / 6 - 0) K (by linarith)
    (vtx4_1 0 le_rfl (by norm_num))
  linarith

theorem sixth5 (A B : ℤ) (hc : IsCoprime A B) (h : (6 : ℤ) ∣ -2 * A + 3 * B) :
    (1 / 6 : ℝ) ≤ ML (wv A B) := by
  obtain ⟨K, hK⟩ := h
  have hK' : (-2 : ℝ) * A + (3 : ℝ) * B = 6 * K := by exact_mod_cast hK
  have := lb_witness A B hc ((1/2 : ℝ) + 0 * (-3 : ℝ)) ((1/3 : ℝ) + 0 * (4 : ℝ)) (1 / 6 - 0) K (by linarith)
    (vtx5_1 0 le_rfl (by norm_num))
  linarith

theorem sixth6 (A B : ℤ) (hc : IsCoprime A B) (h : (6 : ℤ) ∣ -1 * A + 4 * B) :
    (1 / 6 : ℝ) ≤ ML (wv A B) := by
  obtain ⟨K, hK⟩ := h
  have hK' : (-1 : ℝ) * A + (4 : ℝ) * B = 6 * K := by exact_mod_cast hK
  have := lb_witness A B hc ((2/3 : ℝ) + 0 * (-1 : ℝ)) ((1/6 : ℝ) + 0 * (2 : ℝ)) (1 / 6 - 0) K (by linarith)
    (vtx6_1 0 le_rfl (by norm_num))
  linarith

theorem ML_wv_neg (A B : ℤ) : ML (wv (-A) (-B)) = ML (wv A B) := by
  have hw : ∀ i, wv (-A) (-B) i = - wv A B i := by
    intro i
    fin_cases i <;> simp [wv] <;> ring
  have : gap (wv (-A) (-B)) = gap (wv A B) := by
    funext t
    simp only [gap, hw, Int.cast_neg, neg_mul, nearestIntDist_neg]
  unfold ML
  rw [this]

theorem neg_nonzero (A B : ℤ)
    (hn : A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧ 3 * A + 2 * B ≠ 0) :
    -A ≠ 0 ∧ -B ≠ 0 ∧ -A + -B ≠ 0 ∧ 2 * -A + -B ≠ 0 ∧ 3 * -A + -B ≠ 0 ∧ 3 * -A + 2 * -B ≠ 0 := by
  omega

theorem adm_neg (A B : ℤ) (h : Adm A B) : Adm (-A) (-B) := by
  unfold Adm at *
  omega

theorem class_split (A B : ℤ) (hadm : Adm A B) (h2 : ¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B))
    (h3 : ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B)) : poscl A B ∨ poscl (-A) (-B) := by
  obtain ⟨hadm1, hadm2, hadm3, hadm4, hadm5, hadm6⟩ := hadm
  have h2' := not_and_or.1 h2
  have h3' := not_and_or.1 h3
  have hA6 : A % 6 = 0 ∨ A % 6 = 1 ∨ A % 6 = 2 ∨ A % 6 = 3 ∨ A % 6 = 4 ∨ A % 6 = 5 := by omega
  have hB6 : B % 6 = 0 ∨ B % 6 = 1 ∨ B % 6 = 2 ∨ B % 6 = 3 ∨ B % 6 = 4 ∨ B % 6 = 5 := by omega
  unfold poscl
  rcases hA6 with h | h | h | h | h | h <;> rcases hB6 with h' | h' | h' | h' | h' | h' <;>
    first | (exfalso; omega) | omega

theorem poscl_neg_not (A B : ℤ) (hp : poscl (-A) (-B)) : ¬ poscl A B := by
  unfold poscl at *
  omega

theorem Pval_pos (A B : ℤ) (hp : poscl A B) : Pval A B = Prow A B := by
  unfold Pval
  rw [if_pos (by unfold poscl at hp; exact hp)]

theorem Pval_neg (A B : ℤ) (hp : ¬ poscl A B) : Pval A B = Prow (-A) (-B) := by
  unfold Pval
  rw [if_neg (by unfold poscl at hp; exact hp)]

theorem value_full (A B : ℤ) (hc : IsCoprime A B)
    (hn : A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧ 3 * A + 2 * B ≠ 0)
    (hadm : Adm A B) :
    11 ≤ Pval A B ∧ (Pval A B % 6 = 1 ∨ Pval A B % 6 = 5) ∧
      ML (wv A B) = ((Pval A B : ℝ) - 1) / (6 * (Pval A B : ℝ)) := by
  have hg : Int.gcd A B = 1 := Int.isCoprime_iff_gcd_eq_one.1 hc
  have h2 : ¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B) := by
    rintro ⟨h1, h2⟩
    have := Int.dvd_gcd h1 h2
    rw [hg] at this
    norm_num at this
  have h3 : ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B) := by
    rintro ⟨h1, h2⟩
    have := Int.dvd_gcd h1 h2
    rw [hg] at this
    norm_num at this
  rcases class_split A B hadm h2 h3 with hp | hp
  · rw [Pval_pos A B hp]
    exact value_pos A B hg hn hadm hp
  · rw [Pval_neg A B (poscl_neg_not A B hp), ← ML_wv_neg A B]
    exact value_pos (-A) (-B) (Int.isCoprime_iff_gcd_eq_one.1 hc.neg_left.neg_right)
      (neg_nonzero A B hn) (adm_neg A B hadm) hp

/-- Theorem 14.8 (i) and (ii): the Stage I statement for `U_C`. -/
theorem stageI_C : StageI_C := by
  intro A B hc hnz
  have hn : A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ 2 * A + B ≠ 0 ∧ 3 * A + B ≠ 0 ∧ 3 * A + 2 * B ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [wv] using hnz 0
    · simpa [wv] using hnz 1
    · simpa [wv] using hnz 2
    · simpa [wv] using hnz 3
    · simpa [wv] using hnz 4
    · simpa [wv] using hnz 5
  refine ⟨⟨?_, ?_⟩, fun hadm => value_full A B hc hn hadm⟩
  · intro hlt
    by_contra hna
    have hdis : (6 : ℤ) ∣ A - B ∨ (6 : ℤ) ∣ 2 * A - B ∨ (6 : ℤ) ∣ A - 2 * B ∨ (6 : ℤ) ∣ A - 3 * B ∨
        (6 : ℤ) ∣ 2 * A - 3 * B ∨ (6 : ℤ) ∣ A - 4 * B := by
      unfold Adm at hna
      by_contra hcon
      push Not at hcon
      exact hna hcon
    rcases hdis with h | h | h | h | h | h
    · exact absurd (sixth1 A B hc (by omega)) (not_le.2 hlt)
    · exact absurd (sixth2 A B hc (by omega)) (not_le.2 hlt)
    · exact absurd (sixth3 A B hc (by omega)) (not_le.2 hlt)
    · exact absurd (sixth4 A B hc (by omega)) (not_le.2 hlt)
    · exact absurd (sixth5 A B hc (by omega)) (not_le.2 hlt)
    · exact absurd (sixth6 A B hc (by omega)) (not_le.2 hlt)
  · intro hadm
    obtain ⟨h11, -, hv⟩ := value_full A B hc hn hadm
    have hP : (11 : ℝ) ≤ (Pval A B : ℝ) := by exact_mod_cast h11
    rw [hv]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

end Stage1
end Sext6
end LRSpectrumFull
