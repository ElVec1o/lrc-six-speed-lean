/-
# Six-speed Stage I: YGB Lemma 14.7 (the set G >= d on U_C is twelve triangles), direction used (generated)

For `X, Y ∈ [0,1)` and `1/7 ≤ d ≤ 1/6` with all six forms at distance at least `d` from `ℤ`, the point
`(X, Y)` or `(1-X, 1-Y)` lies in one of the six triangles `c_j + ε Q_j`, `ε = 1/6 - d`.
The proof is the 120-way case split of the paper (integer parts of `X+Y, 2X+Y, 3X+Y, 3X+2Y`), each case
closed by `linarith`.
-/
import LRSpectrumFull.Sext6.Stage1.Tri
import Mathlib.Tactic.IntervalCases

namespace LRSpectrumFull
namespace Sext6
namespace Stage1

set_option maxHeartbeats 8000000 in
theorem kappa_cases (X Y d : ℝ) (n1 n2 n3 n4 n5 n6 : ℤ) (hd1 : 1/7 ≤ d) (hd2 : d ≤ 1/6)
    (h1 : d ≤ X - n1 ∧ d ≤ 1 - (X - n1)) (h2 : d ≤ Y - n2 ∧ d ≤ 1 - (Y - n2))
    (h3 : d ≤ X + Y - n3 ∧ d ≤ 1 - (X + Y - n3))
    (h4 : d ≤ 2 * X + Y - n4 ∧ d ≤ 1 - (2 * X + Y - n4))
    (h5 : d ≤ 3 * X + Y - n5 ∧ d ≤ 1 - (3 * X + Y - n5))
    (h6 : d ≤ 3 * X + 2 * Y - n6 ∧ d ≤ 1 - (3 * X + 2 * Y - n6))
    (hX1 : X < 1) (hY1 : Y < 1) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) :
    (tri1 X Y (1/6 - d) ∨ tri2 X Y (1/6 - d) ∨ tri3 X Y (1/6 - d) ∨ tri4 X Y (1/6 - d) ∨
      tri5 X Y (1/6 - d) ∨ tri6 X Y (1/6 - d)) ∨
    (tri1 (1 - X) (1 - Y) (1/6 - d) ∨ tri2 (1 - X) (1 - Y) (1/6 - d) ∨
      tri3 (1 - X) (1 - Y) (1/6 - d) ∨ tri4 (1 - X) (1 - Y) (1/6 - d) ∨
      tri5 (1 - X) (1 - Y) (1/6 - d) ∨ tri6 (1 - X) (1 - Y) (1/6 - d)) := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  obtain ⟨a3, b3⟩ := h3
  obtain ⟨a4, b4⟩ := h4
  obtain ⟨a5, b5⟩ := h5
  obtain ⟨a6, b6⟩ := h6
  have u1 : n1 < 1 := by
    have : (n1 : ℝ) < 1 := by linarith
    exact_mod_cast this
  have l1 : -1 < n1 := by
    have : (-1 : ℝ) < n1 := by linarith
    exact_mod_cast this
  have u2 : n2 < 1 := by
    have : (n2 : ℝ) < 1 := by linarith
    exact_mod_cast this
  have l2 : -1 < n2 := by
    have : (-1 : ℝ) < n2 := by linarith
    exact_mod_cast this
  have u3 : n3 < 2 := by
    have : (n3 : ℝ) < 2 := by linarith
    exact_mod_cast this
  have l3 : -1 < n3 := by
    have : (-1 : ℝ) < n3 := by linarith
    exact_mod_cast this
  have u4 : n4 < 3 := by
    have : (n4 : ℝ) < 3 := by linarith
    exact_mod_cast this
  have l4 : -1 < n4 := by
    have : (-1 : ℝ) < n4 := by linarith
    exact_mod_cast this
  have u5 : n5 < 4 := by
    have : (n5 : ℝ) < 4 := by linarith
    exact_mod_cast this
  have l5 : -1 < n5 := by
    have : (-1 : ℝ) < n5 := by linarith
    exact_mod_cast this
  have u6 : n6 < 5 := by
    have : (n6 : ℝ) < 5 := by linarith
    exact_mod_cast this
  have l6 : -1 < n6 := by
    have : (-1 : ℝ) < n6 := by linarith
    exact_mod_cast this
  interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;> interval_cases n4 <;>
    interval_cases n5 <;> interval_cases n6 <;> push_cast at a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 <;>
    first
    | (exfalso; linarith)
    | exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩) | exact Or.inl (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)) | exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith, by linarith, by linarith⟩)))))) | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩) | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)) | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith, by linarith, by linarith⟩))))))

theorem lemma147 (X Y d : ℝ) (hX0 : 0 ≤ X) (hX1 : X < 1) (hY0 : 0 ≤ Y) (hY1 : Y < 1)
    (hd1 : 1/7 ≤ d) (hd2 : d ≤ 1/6) (hG : Gge d X Y) :
    (tri1 X Y (1/6 - d) ∨ tri2 X Y (1/6 - d) ∨ tri3 X Y (1/6 - d) ∨ tri4 X Y (1/6 - d) ∨
      tri5 X Y (1/6 - d) ∨ tri6 X Y (1/6 - d)) ∨
    (tri1 (1 - X) (1 - Y) (1/6 - d) ∨ tri2 (1 - X) (1 - Y) (1/6 - d) ∨
      tri3 (1 - X) (1 - Y) (1/6 - d) ∨ tri4 (1 - X) (1 - Y) (1/6 - d) ∨
      tri5 (1 - X) (1 - Y) (1/6 - d) ∨ tri6 (1 - X) (1 - Y) (1/6 - d)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hG
  exact kappa_cases X Y d ⌊X⌋ ⌊Y⌋ ⌊X + Y⌋ ⌊2 * X + Y⌋ ⌊3 * X + Y⌋ ⌊3 * X + 2 * Y⌋ hd1 hd2
    (nd_ge_floor g1) (nd_ge_floor g2) (nd_ge_floor g3) (nd_ge_floor g4) (nd_ge_floor g5)
    (nd_ge_floor g6) hX1 hY1 hX0 hY0

end Stage1
end Sext6
end LRSpectrumFull
