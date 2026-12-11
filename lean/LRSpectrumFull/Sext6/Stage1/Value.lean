/-
# Six-speed Stage I: the value of `ML (wv A B)` (generated assembly, 2026-12-10)

`value_assembly`: from the upper-bound lemma (`ε ≥ 1/(6P)` on every triangle) and the lower-bound
witness (a triangle vertex), `ML (wv A B) = (P-1)/(6P)` for `P ≥ 7`.  `clsXY_value`: the six classes of
Table 2.  Real-variable steps: the `Lemma 14.7` split (`lemma147`) and the Bezout time of `lb_witness`.
-/
import LRSpectrumFull.Sext6.Stage1.Statement
import LRSpectrumFull.Sext6.Stage1.L147
import LRSpectrumFull.Sext6.Stage1.ClsA
import LRSpectrumFull.Sext6.Stage1.ClsB

namespace LRSpectrumFull
namespace Sext6
namespace Stage1

theorem value_assembly (A B P : ℤ) (hc : IsCoprime A B) (hP7 : 7 ≤ P)
    (hUB : ∀ (X Y ε : ℝ) (k : ℤ), 0 ≤ ε →
      (tri1 X Y ε ∨ tri2 X Y ε ∨ tri3 X Y ε ∨ tri4 X Y ε ∨ tri5 X Y ε ∨ tri6 X Y ε) →
      (B : ℝ) * X - (A : ℝ) * Y = k → 1 ≤ 6 * (P : ℝ) * ε)
    (hLB : ∃ (X Y : ℝ) (K : ℤ), (B : ℝ) * X - (A : ℝ) * Y = K ∧
      Gge (1/6 - 1/(6 * (P : ℝ))) X Y) :
    ML (wv A B) = ((P : ℝ) - 1) / (6 * (P : ℝ)) := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast hP7
  have hP0 : (0 : ℝ) < P := by linarith
  have hD : ((P : ℝ) - 1) / (6 * (P : ℝ)) = 1/6 - 1/(6 * (P : ℝ)) := by
    field_simp
  have hinv : 0 < 1/(6 * (P : ℝ)) := by positivity
  apply le_antisymm
  · unfold ML
    apply csSup_le (Set.range_nonempty _)
    rintro y ⟨t, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hD7 : (1:ℝ)/7 ≤ ((P : ℝ) - 1) / (6 * (P : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hDlt : ((P : ℝ) - 1) / (6 * (P : ℝ)) < 1/6 := by rw [hD]; linarith
    set d := min (gap (wv A B) t) (1/6) with hd
    have hdg : d ≤ gap (wv A B) t := min_le_left _ _
    have hd6 : d ≤ 1/6 := min_le_right _ _
    have hDd : ((P : ℝ) - 1) / (6 * (P : ℝ)) < d := lt_min hlt hDlt
    have hG := gap_to_Gge A B t d hdg
    have hX0 := Int.fract_nonneg ((A : ℝ) * t)
    have hX1 := Int.fract_lt_one ((A : ℝ) * t)
    have hY0 := Int.fract_nonneg ((B : ℝ) * t)
    have hY1 := Int.fract_lt_one ((B : ℝ) * t)
    have h147 := lemma147 _ _ d hX0 hX1 hY0 hY1 (hD7.trans hDd.le) hd6 hG
    have hε0 : 0 ≤ 1/6 - d := by linarith
    have hεlt : 1/6 - d < 1/(6 * (P : ℝ)) := by rw [hD] at hDd; linarith
    have hfin : (6 * (P : ℝ)) * (1/6 - d) < 1 := by
      have := mul_lt_mul_of_pos_left hεlt (by positivity : (0 : ℝ) < 6 * (P : ℝ))
      rwa [mul_one_div_cancel (by positivity)] at this
    have hXf : Int.fract ((A : ℝ) * t) = (A : ℝ) * t - ⌊(A : ℝ) * t⌋ := (Int.self_sub_floor _).symm
    have hYf : Int.fract ((B : ℝ) * t) = (B : ℝ) * t - ⌊(B : ℝ) * t⌋ := (Int.self_sub_floor _).symm
    rcases h147 with h | h
    · have hk : (B : ℝ) * Int.fract ((A : ℝ) * t) - (A : ℝ) * Int.fract ((B : ℝ) * t) =
          ((A * ⌊(B : ℝ) * t⌋ - B * ⌊(A : ℝ) * t⌋ : ℤ) : ℝ) := by
        rw [hXf, hYf]; push_cast; ring
      have := hUB _ _ (1/6 - d) _ hε0 h hk
      nlinarith
    · have hk : (B : ℝ) * (1 - Int.fract ((A : ℝ) * t)) - (A : ℝ) * (1 - Int.fract ((B : ℝ) * t)) =
          (((B - A) - (A * ⌊(B : ℝ) * t⌋ - B * ⌊(A : ℝ) * t⌋) : ℤ) : ℝ) := by
        rw [hXf, hYf]; push_cast; ring
      have := hUB _ _ (1/6 - d) _ hε0 h hk
      nlinarith
  · obtain ⟨X, Y, K, hK, hG⟩ := hLB
    rw [hD]
    exact lb_witness A B hc X Y _ K hK hG

theorem cls01_value (A B : ℤ) (hc : IsCoprime A B) (hA : A % 6 = 0) (hB : B % 6 = 1)
    (hP7 : 7 ≤ Prow A B) :
    ML (wv A B) = ((Prow A B : ℝ) - 1) / (6 * (Prow A B : ℝ)) := by
  have hPr : Prow A B = Pmax (4 * A + 1 * B) (-1 * A + 1 * B) (-2 * A + -1 * B) (-1 * A + -1 * B) := by simp [Prow, hA, hB]
  refine value_assembly A B (Prow A B) hc hP7 ?_ ?_
  · intro X Y ε k h0 h hk
    exact cls01_ub A B (Prow A B) k X Y ε hA hB (by rw [hPr]; exact Pmax_ge1 _ _ _ _) (by rw [hPr]; exact Pmax_ge2 _ _ _ _)
      (by rw [hPr]; exact Pmax_ge3 _ _ _ _) (by rw [hPr]; exact Pmax_ge4 _ _ _ _) h0 h hk
  · exact cls01_lb A B (Prow A B) hA hB hP7 (by rw [hPr]; exact Pmax_choice _ _ _ _)

theorem cls10_value (A B : ℤ) (hc : IsCoprime A B) (hA : A % 6 = 1) (hB : B % 6 = 0)
    (hP7 : 7 ≤ Prow A B) :
    ML (wv A B) = ((Prow A B : ℝ) - 1) / (6 * (Prow A B : ℝ)) := by
  have hPr : Prow A B = Pmax (1 * A + -1 * B) (1 * A + 2 * B) (-5 * A + -2 * B) (-5 * A + -3 * B) := by simp [Prow, hA, hB]
  refine value_assembly A B (Prow A B) hc hP7 ?_ ?_
  · intro X Y ε k h0 h hk
    exact cls10_ub A B (Prow A B) k X Y ε hA hB (by rw [hPr]; exact Pmax_ge1 _ _ _ _) (by rw [hPr]; exact Pmax_ge2 _ _ _ _)
      (by rw [hPr]; exact Pmax_ge3 _ _ _ _) (by rw [hPr]; exact Pmax_ge4 _ _ _ _) h0 h hk
  · exact cls10_lb A B (Prow A B) hA hB hP7 (by rw [hPr]; exact Pmax_choice _ _ _ _)

theorem cls13_value (A B : ℤ) (hc : IsCoprime A B) (hA : A % 6 = 1) (hB : B % 6 = 3)
    (hP7 : 7 ≤ Prow A B) :
    ML (wv A B) = ((Prow A B : ℝ) - 1) / (6 * (Prow A B : ℝ)) := by
  have hPr : Prow A B = Pmax (4 * A + 1 * B) (4 * A + 3 * B) (1 * A + 2 * B) (-5 * A + -2 * B) := by simp [Prow, hA, hB]
  refine value_assembly A B (Prow A B) hc hP7 ?_ ?_
  · intro X Y ε k h0 h hk
    exact cls13_ub A B (Prow A B) k X Y ε hA hB (by rw [hPr]; exact Pmax_ge1 _ _ _ _) (by rw [hPr]; exact Pmax_ge2 _ _ _ _)
      (by rw [hPr]; exact Pmax_ge3 _ _ _ _) (by rw [hPr]; exact Pmax_ge4 _ _ _ _) h0 h hk
  · exact cls13_lb A B (Prow A B) hA hB hP7 (by rw [hPr]; exact Pmax_choice _ _ _ _)

theorem cls14_value (A B : ℤ) (hc : IsCoprime A B) (hA : A % 6 = 1) (hB : B % 6 = 4)
    (hP7 : 7 ≤ Prow A B) :
    ML (wv A B) = ((Prow A B : ℝ) - 1) / (6 * (Prow A B : ℝ)) := by
  have hPr : Prow A B = Pmax (5 * A + 2 * B) (1 * A + 1 * B) (-1 * A + 0 * B) (-5 * A + -3 * B) := by simp [Prow, hA, hB]
  refine value_assembly A B (Prow A B) hc hP7 ?_ ?_
  · intro X Y ε k h0 h hk
    exact cls14_ub A B (Prow A B) k X Y ε hA hB (by rw [hPr]; exact Pmax_ge1 _ _ _ _) (by rw [hPr]; exact Pmax_ge2 _ _ _ _)
      (by rw [hPr]; exact Pmax_ge3 _ _ _ _) (by rw [hPr]; exact Pmax_ge4 _ _ _ _) h0 h hk
  · exact cls14_lb A B (Prow A B) hA hB hP7 (by rw [hPr]; exact Pmax_choice _ _ _ _)

theorem cls15_value (A B : ℤ) (hc : IsCoprime A B) (hA : A % 6 = 1) (hB : B % 6 = 5)
    (hP7 : 7 ≤ Prow A B) :
    ML (wv A B) = ((Prow A B : ℝ) - 1) / (6 * (Prow A B : ℝ)) := by
  have hPr : Prow A B = Pmax (4 * A + 3 * B) (-1 * A + 0 * B) (-2 * A + -1 * B) (-1 * A + -2 * B) := by simp [Prow, hA, hB]
  refine value_assembly A B (Prow A B) hc hP7 ?_ ?_
  · intro X Y ε k h0 h hk
    exact cls15_ub A B (Prow A B) k X Y ε hA hB (by rw [hPr]; exact Pmax_ge1 _ _ _ _) (by rw [hPr]; exact Pmax_ge2 _ _ _ _)
      (by rw [hPr]; exact Pmax_ge3 _ _ _ _) (by rw [hPr]; exact Pmax_ge4 _ _ _ _) h0 h hk
  · exact cls15_lb A B (Prow A B) hA hB hP7 (by rw [hPr]; exact Pmax_choice _ _ _ _)

theorem cls23_value (A B : ℤ) (hc : IsCoprime A B) (hA : A % 6 = 2) (hB : B % 6 = 3)
    (hP7 : 7 ≤ Prow A B) :
    ML (wv A B) = ((Prow A B : ℝ) - 1) / (6 * (Prow A B : ℝ)) := by
  have hPr : Prow A B = Pmax (5 * A + 3 * B) (-1 * A + 1 * B) (-4 * A + -1 * B) (-4 * A + -3 * B) := by simp [Prow, hA, hB]
  refine value_assembly A B (Prow A B) hc hP7 ?_ ?_
  · intro X Y ε k h0 h hk
    exact cls23_ub A B (Prow A B) k X Y ε hA hB (by rw [hPr]; exact Pmax_ge1 _ _ _ _) (by rw [hPr]; exact Pmax_ge2 _ _ _ _)
      (by rw [hPr]; exact Pmax_ge3 _ _ _ _) (by rw [hPr]; exact Pmax_ge4 _ _ _ _) h0 h hk
  · exact cls23_lb A B (Prow A B) hA hB hP7 (by rw [hPr]; exact Pmax_choice _ _ _ _)

end Stage1
end Sext6
end LRSpectrumFull
