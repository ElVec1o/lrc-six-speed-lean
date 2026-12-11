/-
# Six-speed Stage I: basic tools (2026-12-10)

`wv A B = (A, B, A+B, 2A+B, 3A+B, 3A+2B)` (the family `U_C`), the predicate `Gge d X Y`
("all six forms are at distance at least `d` from the integers"), and the passage between times
`t` and torus points `(X,Y) = (A t, B t) mod 1`.  No `sorry`, no `native_decide`.
-/
import LRSpectrumFull.DValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Coprime.Basic

namespace LRSpectrumFull
namespace Sext6
namespace Stage1

/-- The six speeds `(A, B, A+B, 2A+B, 3A+B, 3A+2B)` of the family `U_C`. -/
def wv (A B : ℤ) : Fin 6 → ℤ := ![A, B, A + B, 2 * A + B, 3 * A + B, 3 * A + 2 * B]

/-- All six linear forms in `(X, Y)` are at distance at least `d` from `ℤ`. -/
def Gge (d X Y : ℝ) : Prop :=
  d ≤ nearestIntDist X ∧ d ≤ nearestIntDist Y ∧ d ≤ nearestIntDist (X + Y) ∧
  d ≤ nearestIntDist (2 * X + Y) ∧ d ≤ nearestIntDist (3 * X + Y) ∧
  d ≤ nearestIntDist (3 * X + 2 * Y)

theorem nd_ge_int {S c : ℝ} (n : ℤ) (hc : 0 < c) (h0 : c ≤ S - n) (h1 : S - n ≤ 1 - c) :
    c ≤ nearestIntDist S := by
  have e : nearestIntDist S = nearestIntDist (S - n) := by
    have := nearestIntDist_add_int (S - n) n
    rwa [sub_add_cancel] at this
  rw [e]
  exact nearestIntDist_ge (by linarith) (by linarith) h0 (by linarith)

theorem nd_ge_floor {S c : ℝ} (h : c ≤ nearestIntDist S) :
    c ≤ S - ⌊S⌋ ∧ c ≤ 1 - (S - ⌊S⌋) := by
  have hf : Int.fract S = S - ⌊S⌋ := (Int.self_sub_floor S).symm
  unfold nearestIntDist at h
  rw [hf] at h
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

/-- Reduction of an integer combination of `x, y` to their fractional parts. -/
theorem nd_lin (a b : ℤ) (x y : ℝ) :
    nearestIntDist ((a : ℝ) * x + b * y) =
      nearestIntDist ((a : ℝ) * Int.fract x + b * Int.fract y) := by
  have hx : x = Int.fract x + ((⌊x⌋ : ℤ) : ℝ) := by linarith [Int.floor_add_fract x]
  have hy : y = Int.fract y + ((⌊y⌋ : ℤ) : ℝ) := by linarith [Int.floor_add_fract y]
  have : (a : ℝ) * x + b * y =
      ((a : ℝ) * Int.fract x + b * Int.fract y) + ((a * ⌊x⌋ + b * ⌊y⌋ : ℤ) : ℝ) := by
    push_cast
    linear_combination (a : ℝ) * hx + (b : ℝ) * hy
  rw [this, nearestIntDist_add_int]

/-- From a time with gap at least `d` to a torus point with `Gge`. -/
theorem gap_to_Gge (A B : ℤ) (t d : ℝ) (h : d ≤ gap (wv A B) t) :
    Gge d (Int.fract ((A : ℝ) * t)) (Int.fract ((B : ℝ) * t)) := by
  have hi : ∀ i, d ≤ nearestIntDist (((wv A B i : ℤ) : ℝ) * t) := fun i => h.trans (gap_le _ t i)
  have key : ∀ p q : ℤ, nearestIntDist (((p * A + q * B : ℤ) : ℝ) * t) =
      nearestIntDist ((p : ℝ) * Int.fract ((A : ℝ) * t) + q * Int.fract ((B : ℝ) * t)) := by
    intro p q
    rw [← nd_lin p q ((A : ℝ) * t) ((B : ℝ) * t)]
    congr 1
    push_cast
    ring
  have e : ∀ i (p q : ℤ), wv A B i = p * A + q * B →
      d ≤ nearestIntDist ((p : ℝ) * Int.fract ((A : ℝ) * t) + q * Int.fract ((B : ℝ) * t)) := by
    intro i p q hw
    rw [← key p q, ← hw]
    exact hi i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using e 0 1 0 (by simp [wv])
  · simpa using e 1 0 1 (by simp [wv])
  · simpa using e 2 1 1 (by simp [wv])
  · simpa using e 3 2 1 (by simp [wv])
  · simpa using e 4 3 1 (by simp [wv])
  · simpa using e 5 3 2 (by simp [wv])

/-- From a torus point with `Gge` and integer offsets to a time with gap at least `d`. -/
theorem gap_ge_of_Gge (A B : ℤ) (t d X Y : ℝ) (a b : ℤ) (hX : (A : ℝ) * t = X + a)
    (hY : (B : ℝ) * t = Y + b) (hG : Gge d X Y) : d ≤ gap (wv A B) t := by
  have key : ∀ p q : ℤ, nearestIntDist (((p * A + q * B : ℤ) : ℝ) * t) =
      nearestIntDist ((p : ℝ) * X + q * Y) := by
    intro p q
    have : ((p * A + q * B : ℤ) : ℝ) * t = ((p : ℝ) * X + q * Y) + ((p * a + q * b : ℤ) : ℝ) := by
      push_cast
      linear_combination (p : ℝ) * hX + (q : ℝ) * hY
    rw [this, nearestIntDist_add_int]
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hG
  apply le_gap
  intro i
  fin_cases i
  · have h := key 1 0
    have e : (wv A B 0) = 1 * A + 0 * B := by simp [wv]
    simp only [Fin.zero_eta, e, h]
    simpa using g0
  · have h := key 0 1
    have e : (wv A B 1) = 0 * A + 1 * B := by simp [wv]
    simp only [Fin.mk_one, e, h]
    simpa using g1
  · have h := key 1 1
    have e : (wv A B 2) = 1 * A + 1 * B := by simp [wv]
    simp only [Fin.reduceFinMk, e, h]
    simpa using g2
  · have h := key 2 1
    have e : (wv A B 3) = 2 * A + 1 * B := by simp [wv]
    simp only [Fin.reduceFinMk, e, h]
    simpa using g3
  · have h := key 3 1
    have e : (wv A B 4) = 3 * A + 1 * B := by simp [wv]
    simp only [Fin.reduceFinMk, e, h]
    simpa using g4
  · have h := key 3 2
    have e : (wv A B 5) = 3 * A + 2 * B := by simp [wv]
    simp only [Fin.reduceFinMk, e, h]
    simpa using g5

/-- **Witness lemma.**  If `B X - A Y` is an integer and `Gge d X Y`, then `d ≤ ML (wv A B)`
(coprimality of `A, B` gives a time `t` with `(At, Bt) ≡ (X, Y)`). -/
theorem lb_witness (A B : ℤ) (hc : IsCoprime A B) (X Y d : ℝ) (K : ℤ)
    (hK : (B : ℝ) * X - (A : ℝ) * Y = K) (hG : Gge d X Y) : d ≤ ML (wv A B) := by
  obtain ⟨u, v, huv⟩ := hc
  have huvR : (u : ℝ) * A + v * B = 1 := by exact_mod_cast huv
  have hX : (A : ℝ) * ((u : ℝ) * X + v * Y) = X + ((-(v * K) : ℤ) : ℝ) := by
    push_cast
    linear_combination X * huvR - (v : ℝ) * hK
  have hY : (B : ℝ) * ((u : ℝ) * X + v * Y) = Y + ((u * K : ℤ) : ℝ) := by
    push_cast
    linear_combination Y * huvR + (u : ℝ) * hK
  exact (gap_ge_of_Gge A B _ d X Y _ _ hX hY hG).trans (gap_le_ML _ _)

end Stage1
end Sext6
end LRSpectrumFull
