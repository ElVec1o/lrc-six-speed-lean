import LRSpectrumFull.Sext6.Gen6.LaneB.LeafBox26

/-!
# Lane B, n = 6, step 2: everything of `Fate .leaf` at a node leaf except U, from `leafOK`   (2026-12-10)
Port of Gen5 `leaf_fate`. `hpp` (polygon indices in range) is not checked by `leafOK`, as at n = 5.
-/

namespace Gen6

open Matrix RealInnerProductSpace

theorem leaf_fate6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) (L : Leaf)
    (hL : leafOK P [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]
      (quad P.adj [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]) L = true)
    (hpp : ∀ k, k < 4 → L.pp.getD k 0 < L.poly.length)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t)) :
    ∃ c1 c2 : Int, (0 < c1 ∨ (c1 = 0 ∧ 0 < c2)) ∧ c1.natAbs ≤ L.e1 ∧ c2.natAbs ≤ L.e2 ∧
      (uKeep (leafData P.b P.D L).bp L.J [c1, c2] = true → keepI2 L (leafData P.b P.D L) c1 c2) ∧
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ j : Fin 6, (v j : ℝ) = lam * ((lineVec (leafData P.b P.D L).bp c1 c2).getD j 0 : ℤ) := by
  have hL' := hL
  simp only [leafOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL'
  obtain ⟨⟨⟨hM, hy⟩, hyc⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hbord⟩, hX⟩, -⟩, hb⟩, hpo⟩, hbox⟩, -⟩, -⟩, -⟩⟩ := hL'
  obtain ⟨s, hs1, hnorm, lam, hlam0, hlam⟩ := leaf_line6 R hR v hv hs hF h0 h1 N4 P hP L.M hM
  have hbx := leaf_box6 R hR v hv hs hF h0 h1 N4 P hP L hM hb hpo hbox hpp hNL s hs1
  refine ⟨_, _, (by
    rcases hnorm with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simp only [leafData]; rw [h, mul_zero], h'⟩), hbx.1, hbx.2, fun hU => ?_, lam, hlam0, hlam⟩
  refine ⟨leaf_gcd6 R hR v hs hF h0 h1 N4 P hP L hM hX s hs1,
    leaf_poly6 R hR v hv hs hF h0 h1 N4 P hP L hM hpo hNL s hs1,
    Or.inr ⟨leaf_ball6 R hR v hv hs hF h0 h1 N4 P hP L hM hb hNL s hs1, leaf_R6 R hR v hs hF h0 h1 N4 P hP L hM s hs1,
      leaf_rplus6 R hR v hs hF h0 h1 N4 P hP L hM hy hyc hbord s hs1, hU⟩⟩

end Gen6

#print axioms Gen6.leaf_fate6
