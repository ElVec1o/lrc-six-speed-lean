import LRSpectrumFull.Sext6.Gen6.LaneB.Spor6
import LRSpectrumFull.Sext6.Stage1.Final
import LRSpectrumFull.Sext6.Stage1.TentAB
import LRSpectrumFull.L5WP1.BoxPerm
import LRSpectrumFull.ObsD0

/-!
# Lane B, n = 6: the explicit exceptional set `Exc6` and `Exc6 → ¬ lonely`   (2026-12-10)

`Exc6 v`: `|v|` is a positive integer multiple of a permutation of
* one of the nine sporadic found lines (`spor6`), or
* `(1,2,3,4,5,6s)` (U_A) or `(1,3,4,5,9,6s)` (U_B), `s ≥ 1`, or
* `|wv A B|` with `A, B` coprime, `Adm A B`, nonzero entries (U_C, YGB 14.8 / Cordella 5.3).
Sufficiency: `Spor6` (cover chains), Stage I `stageI_A/B/C`; invariance `ML_abs`, `ML_perm`, `ML_smul_pos`.
-/

namespace Gen6L

open LRSpectrumFull LRSpectrumFull.Sext6.Stage1

def ExcAbs6 (w v : Fin 6 → ℤ) : Prop := ∃ k : ℤ, 1 ≤ k ∧ ∃ σ : Equiv.Perm (Fin 6), ∀ i, |v i| = k * w (σ i)

def spor6 : List (List ℕ) :=
  [[1,2,3,5,8,18], [1,2,5,6,7,8], [1,3,4,5,7,24], [1,3,4,5,18,46], [1,4,5,6,7,22], [1,4,5,6,7,33],
   [2,3,5,6,8,11], [2,5,6,7,8,11], [2,5,6,8,10,11]]

/-- **The explicit exceptional set at n = 6.** -/
def Exc6 (v : Fin 6 → ℤ) : Prop :=
  (∃ l ∈ spor6, ExcAbs6 (v6 l) v) ∨
  (∃ s : ℕ, 1 ≤ s ∧ (ExcAbs6 (vA s) v ∨ ExcAbs6 (vB s) v)) ∨
  (∃ A B : ℤ, IsCoprime A B ∧ Adm A B ∧ (∀ i, wv A B i ≠ 0) ∧ ExcAbs6 (fun i => |wv A B i|) v)

def Lonely6 (v : Fin 6 → ℤ) : Prop := ∃ t : ℝ, ∀ i, (1 : ℝ) / 6 ≤ nearestIntDist ((v i : ℝ) * t)

theorem ML_excAbs6 (w v : Fin 6 → ℤ) (h : ExcAbs6 w v) : ML v = ML w := by
  obtain ⟨k, hk, σ, hσ⟩ := h
  rw [← L5W.ML_abs v]
  have e : (fun i => |v i|) = fun i => k * (fun j => w (σ j)) i := funext hσ
  rw [e, ML_smul_pos k hk, L5W.ML_perm σ w]

theorem not_lonely6_of_ML (v : Fin 6 → ℤ) (h : ML v < 1 / 6) : ¬ Lonely6 v := by
  rintro ⟨t, ht⟩
  have h1 : (1 : ℝ) / 6 ≤ gap v t := le_gap v t _ ht
  have h2 : gap v t ≤ ML v := le_csSup (bddAbove_range_gap v) ⟨t, rfl⟩
  linarith

theorem frac6_lt (s : ℝ) (hs : 0 ≤ s) : s / (6 * s + 1) < 1 / 6 := by
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem spor6_ML : ∀ l ∈ spor6, ML (v6 l) < 1 / 6 := by
  intro l hl
  simp only [spor6, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [spor6_1, spor6_2, spor6_3, spor6_4, spor6_5, spor6_6, spor6_7, spor6_8, spor6_9]

theorem vA_ML (s : ℕ) (hs : 1 ≤ s) : ML (vA s) < 1 / 6 := by
  rw [stageI_A s hs]; exact frac6_lt _ (by positivity)

theorem vB_ML (s : ℕ) (hs : 1 ≤ s) : ML (vB s) < 1 / 6 := by
  rcases Nat.lt_or_ge s 2 with h | h
  · obtain rfl : s = 1 := by omega
    rw [stageI_B.2]; norm_num
  · rw [stageI_B.1 s h]; exact frac6_lt _ (by positivity)

theorem wv_ML (A B : ℤ) (hc : IsCoprime A B) (ha : Adm A B) (hz : ∀ i, wv A B i ≠ 0) :
    ML (fun i => |wv A B i|) < 1 / 6 := by
  rw [L5W.ML_abs]; exact ((stageI_C A B hc hz).1).2 ha

/-- **Sufficiency at n = 6.** -/
theorem exc6_not_lonely (v : Fin 6 → ℤ) (h : Exc6 v) : ¬ Lonely6 v := by
  apply not_lonely6_of_ML
  rcases h with ⟨l, hl, hx⟩ | ⟨s, hs, hx | hx⟩ | ⟨A, B, hc, ha, hz, hx⟩
  · rw [ML_excAbs6 _ _ hx]; exact spor6_ML l hl
  · rw [ML_excAbs6 _ _ hx]; exact vA_ML s hs
  · rw [ML_excAbs6 _ _ hx]; exact vB_ML s hs
  · rw [ML_excAbs6 _ _ hx]; exact wv_ML A B hc ha hz

end Gen6L

#print axioms Gen6L.exc6_not_lonely
