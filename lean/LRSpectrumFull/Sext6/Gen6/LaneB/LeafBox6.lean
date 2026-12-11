import LRSpectrumFull.Sext6.Gen6.LaneB.LeafRplus6

/-!
# Lane B, n = 6: the node-leaf box (port of Gen5 LeafBox) `|c₁| ≤ e₁`, `|c₂| ≤ e₂` (`leafBoxOK`)   (2026-12-10)

Per coordinate, `leafBoxOK` gives either the ellipse bound (`c₁² D' ≤ a₂₂ N'`, an algebraic identity, with the leaf
ball bound of `leaf_ball`) or the parallelogram bound (Cramer's rule on two vertex differences, with the strip
`|c·(p − p')| < q` from `polyKill = false`). The parallelogram branch needs the vertex indices `L.pp` to be in range
(hypothesis `hpp`; `leafOK` does not check this, see LANE_B.md).
-/

namespace Gen6

open Matrix RealInnerProductSpace

/-- algebra: `c₁² D' ≤ a₂₂ N'` and `c₂² D' ≤ a₁₁ N'` -/
theorem leaf_cs6 (d : LD) (c1 c2 : Int) (hD : d.D = d.a11 * d.a22 - d.a12 * d.a12) :
    c1 * c1 * d.D ≤ d.a22 * adjN2 d c1 c2 ∧ c2 * c2 * d.D ≤ d.a11 * adjN2 d c1 c2 := by
  rw [hD]; simp only [adjN2]
  constructor
  · nlinarith [sq_nonneg (d.a22 * c2 + d.a12 * c1)]
  · nlinarith [sq_nonneg (d.a11 * c1 + d.a12 * c2)]

theorem leafData_D6 (b : List (List Int)) (Dp : Int) (L : Leaf) :
    (leafData b Dp L).D = (leafData b Dp L).a11 * (leafData b Dp L).a22 - (leafData b Dp L).a12 * (leafData b Dp L).a12 := by
  simp only [leafData]; ring

theorem leafData_a_nonneg6 (b : List (List Int)) (Dp : Int) (L : Leaf) : 0 ≤ (leafData b Dp L).a11 ∧ 0 ≤ (leafData b Dp L).a22 := by
  simp only [leafData]; exact ⟨dot_self_nonneg _, dot_self_nonneg _⟩

/-- ellipse branch, one coordinate -/
theorem box_ell6 (D N a c E r : Int) (hD : 0 < D) (ha : 0 ≤ a) (hcs : c * c * D ≤ a * N)
    (hball : 4 * r * r * N < D * P60) (hbr : a * P60 < E * E * 4 * r * r) (hE : 0 < E) : |c| < E := by
  have hr : 0 < 4 * r * r := by
    have : 0 ≤ a * P60 := mul_nonneg ha (by norm_num [P60])
    nlinarith
  have h1 : c * c * D * (4 * r * r) ≤ a * N * (4 * r * r) := mul_le_mul_of_nonneg_right hcs hr.le
  have h2 : a * (4 * r * r * N) ≤ a * (D * P60) := mul_le_mul_of_nonneg_left hball.le ha
  have h3 : D * (a * P60) < D * (E * E * 4 * r * r) := mul_lt_mul_of_pos_left hbr hD
  have h4 : c * c * (D * (4 * r * r)) < E * E * (D * (4 * r * r)) := by nlinarith
  have h5 : c * c < E * E := lt_of_mul_lt_mul_right h4 (by positivity)
  exact abs_lt_of_sq_lt_sq (by nlinarith) hE.le

/-- parallelogram branch, one coordinate: `c·det = u d' − w b` with `|u|, |w| < q` -/
theorem box_par6 (c u w b d' dt q E : Int) (hq : 0 < q) (hu : |u| < q) (hw : |w| < q)
    (hc : |c| * dt = |u * d' - w * b|) (hdt : 0 < dt) (hb : q * (|b| + |d'|) ≤ E * dt) (hE : 0 < E) : |c| < E := by
  have hu' : |u| ≤ q - 1 := by omega
  have hw' : |w| ≤ q - 1 := by omega
  have h1 : |u * d' - w * b| ≤ |u| * |d'| + |w| * |b| := by
    calc |u * d' - w * b| ≤ |u * d'| + |w * b| := abs_sub _ _
      _ = |u| * |d'| + |w| * |b| := by rw [abs_mul, abs_mul]
  have h2 : |u| * |d'| + |w| * |b| ≤ (q - 1) * (|b| + |d'|) := by
    nlinarith [abs_nonneg d', abs_nonneg b, abs_nonneg u, abs_nonneg w]
  by_cases h0 : |b| + |d'| = 0
  · have hb0 : b = 0 := abs_eq_zero.1 (by linarith [abs_nonneg b, abs_nonneg d'])
    have hd0 : d' = 0 := abs_eq_zero.1 (by linarith [abs_nonneg b, abs_nonneg d'])
    rw [hb0, hd0] at hc; simp at hc
    rcases hc with h | h
    · rw [h]; simpa using hE
    · omega
  · have hpos : 0 < |b| + |d'| := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have : |c| * dt < E * dt := by nlinarith
    exact lt_of_mul_lt_mul_right this hdt.le

theorem natAbs_le_of_abs_lt6 (c : Int) (e : Nat) (h : |c| < (e : Int) + 1) : c.natAbs ≤ e := by
  have : (c.natAbs : Int) = |c| := Int.natCast_natAbs c
  omega

end Gen6

#print axioms Gen6.leaf_cs6
#print axioms Gen6.box_ell6
#print axioms Gen6.box_par6
