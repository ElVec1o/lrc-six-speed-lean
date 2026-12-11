/-
# Six-speed Stage I: statements (2026-12-10)

Stage I of the six-speed classification (YGB arXiv 2610.40694v3 Theorems 14.6, 14.8; Cordella arXiv
2609.03444 Theorem 5.3): the values of `ML` on the three families `U_A`, `U_B`, `U_C`.
All statements are `Prop`-valued definitions; the proofs are in `TentAB.lean`, `Value.lean`, `Final.lean`
(`stageI_A`, `stageI_B`, `stageI_C`).  Nothing here is an axiom or a hypothesis of anything.

* `vA s = (1,2,3,4,5,6s)` and `vB s = (1,3,4,5,9,6s)`: `ML (vA s) = s/(6s+1)` (`s ≥ 1`),
  `ML (vB s) = s/(6s+1)` (`s ≥ 2`), `ML (vB 1) = 2/13`.
* `wv A B = (A, B, A+B, 2A+B, 3A+B, 3A+2B)`, `A, B` coprime with all six entries nonzero:
  `ML (wv A B) < 1/6` iff `Adm A B` (6 divides none of `A-B, 2A-B, A-2B, A-3B, 2A-3B, A-4B`), and then
  `ML (wv A B) = (P-1)/(6P)` with `P = Pval A B` the largest of the four integers of Table 2 for the class
  of `(A,B)` or of `(-A,-B)` modulo 6; moreover `P ≥ 11` and `P ≡ ±1 (mod 6)`.
-/
import LRSpectrumFull.Sext6.Stage1.Basic

namespace LRSpectrumFull
namespace Sext6
namespace Stage1

/-- `(1, 2, 3, 4, 5, 6s)`. -/
def vA (s : ℕ) : Fin 6 → ℤ := ![1, 2, 3, 4, 5, 6 * (s : ℤ)]

/-- `(1, 3, 4, 5, 9, 6s)`. -/
def vB (s : ℕ) : Fin 6 → ℤ := ![1, 3, 4, 5, 9, 6 * (s : ℤ)]

/-- Maximum of four integers. -/
def Pmax (a b c d : ℤ) : ℤ := max (max a b) (max c d)

theorem Pmax_ge1 (a b c d : ℤ) : a ≤ Pmax a b c d := by unfold Pmax; omega
theorem Pmax_ge2 (a b c d : ℤ) : b ≤ Pmax a b c d := by unfold Pmax; omega
theorem Pmax_ge3 (a b c d : ℤ) : c ≤ Pmax a b c d := by unfold Pmax; omega
theorem Pmax_ge4 (a b c d : ℤ) : d ≤ Pmax a b c d := by unfold Pmax; omega
theorem Pmax_choice (a b c d : ℤ) :
    Pmax a b c d = a ∨ Pmax a b c d = b ∨ Pmax a b c d = c ∨ Pmax a b c d = d := by
  unfold Pmax; omega

/-- Table 2 of YGB Theorem 14.8 (= Cordella Theorem 5.3), the six pairs `(A mod 6, B mod 6)`:
the largest of the four listed forms; `0` outside these six classes. -/
def Prow (A B : ℤ) : ℤ :=
  if A % 6 = 0 ∧ B % 6 = 1 then Pmax (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B)
  else   if A % 6 = 1 ∧ B % 6 = 0 then Pmax (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B)
  else   if A % 6 = 1 ∧ B % 6 = 3 then Pmax (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B)
  else   if A % 6 = 1 ∧ B % 6 = 4 then Pmax (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B)
  else   if A % 6 = 1 ∧ B % 6 = 5 then Pmax (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B)
  else   if A % 6 = 2 ∧ B % 6 = 3 then Pmax (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B)
  else 0

/-- The integer `P(A, B)` of Theorem 14.8: the row of Table 2 for the class of `(A, B)` modulo 6, or,
if `(-A, -B)` is in the table, the row evaluated at `(-A, -B)`. -/
def Pval (A B : ℤ) : ℤ :=
  if (A % 6 = 0 ∧ B % 6 = 1) ∨ (A % 6 = 1 ∧ B % 6 = 0) ∨ (A % 6 = 1 ∧ B % 6 = 3) ∨
      (A % 6 = 1 ∧ B % 6 = 4) ∨ (A % 6 = 1 ∧ B % 6 = 5) ∨ (A % 6 = 2 ∧ B % 6 = 3)
  then Prow A B else Prow (-A) (-B)

/-- Theorem 14.8 (i) side condition: 6 divides none of `A-B, 2A-B, A-2B, A-3B, 2A-3B, A-4B`. -/
def Adm (A B : ℤ) : Prop :=
  ¬ (6 : ℤ) ∣ A - B ∧ ¬ (6 : ℤ) ∣ 2 * A - B ∧ ¬ (6 : ℤ) ∣ A - 2 * B ∧ ¬ (6 : ℤ) ∣ A - 3 * B ∧
  ¬ (6 : ℤ) ∣ 2 * A - 3 * B ∧ ¬ (6 : ℤ) ∣ A - 4 * B

/-- **Stage I, family `U_A`** (YGB Theorem 14.6): `ML (1,2,3,4,5,6s) = s/(6s+1)`, `s ≥ 1`. -/
def StageI_A : Prop := ∀ s : ℕ, 1 ≤ s → ML (vA s) = (s : ℝ) / (6 * s + 1)

/-- **Stage I, family `U_B`** (YGB Theorem 14.6): `ML (1,3,4,5,9,6s) = s/(6s+1)` for `s ≥ 2`
and `ML (1,3,4,5,9,6) = 2/13`. -/
def StageI_B : Prop :=
  (∀ s : ℕ, 2 ≤ s → ML (vB s) = (s : ℝ) / (6 * s + 1)) ∧ ML (vB 1) = 2 / 13

/-- **Stage I, family `U_C`** (YGB Theorem 14.8 (i), (ii); Cordella Theorem 5.3). -/
def StageI_C : Prop :=
  ∀ A B : ℤ, IsCoprime A B → (∀ i, wv A B i ≠ 0) →
    (ML (wv A B) < 1 / 6 ↔ Adm A B) ∧
    (Adm A B →
      11 ≤ Pval A B ∧ (Pval A B % 6 = 1 ∨ Pval A B % 6 = 5) ∧
      ML (wv A B) = ((Pval A B : ℝ) - 1) / (6 * (Pval A B : ℝ)))

end Stage1
end Sext6
end LRSpectrumFull
