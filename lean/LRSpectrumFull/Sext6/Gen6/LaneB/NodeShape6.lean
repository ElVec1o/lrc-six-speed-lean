import LRSpectrumFull.Sext6.Gen6.LaneB.MkNFShape6

/-! # Lane B, n = 6: node completeness with only checker-acceptance hypotheses   (2026-12-10)

The five raw-data facts of `surv3_complete'` follow from `child6OK` on a node child: `node3DataOK` checks
`0 < D`, the `J` lengths, `ball.t.length = b.length`, `b = M.map _` with `M.length + 1 = c.length = 4`,
and `ab = matVec (rows3 _) _` has length 3 by construction. -/

namespace Gen6.LB

open Gen6

theorem node_raw6 (R : Rep6) (ch : Child6) (P : Node3) (hc : child6OK R ch = true) (hk : ch.k = .node P) :
    P.ab.length = 3 ∧ (∀ bl ∈ P.balls, bl.t.length = 3) ∧ 0 < P.D ∧ P.b.length = 3 ∧
      (∀ q ∈ P.J, q.2.length = 3) ∧ P.fast = mkNF lvlNode (rows3 P.adj) P.ab P.D R.D (rmaxOf P.balls) P.balls P.b P.J := by
  simp only [child6OK, hk, forceI_eq, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hc4, hn⟩ := hc
  simp only [node3OK, Bool.and_eq_true] at hn
  obtain ⟨⟨hd, -⟩, -⟩ := hn
  simp only [node3DataOK, forceI_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hd
  obtain ⟨hm, -, -, hb, -, -, -, -, -, hD, -, -, hab, -, hJ, -, -, hballs, -, -, hF⟩ := hd
  have hM : P.M.length = 3 := by
    simp only [mOK, Bool.and_eq_true, beq_iff_eq] at hm; omega
  have hb3 : P.b.length = 3 := by rw [hb, List.length_map, hM]
  refine ⟨by rw [hab]; simp [matVec, rows3], fun bl h => ?_, hD, hb3, fun q h => (hJ q h).2.2, hF.symm⟩
  have := hballs bl h
  simp only [ballOK, Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1.1.2, hb3]

/-- Node completeness of the line-wise checker from checker acceptance (`child6OK`) only. -/
theorem surv3_complete'' (R : Rep6) (ch : Child6) (P : Node3) (hc : child6OK R ch = true) (hk : ch.k = .node P)
    (x y z : Int) (hn : 0 < x ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y = 0 ∧ 0 < z))
    (hx : x.natAbs ≤ P.B.getD 0 0) (hy : y.natAbs ≤ P.B.getD 1 0) (hz : z.natAbs ≤ P.B.getD 2 0)
    (hkeep : keepF P.b P.J P.fast [pp x, pp y, pp z] = true) :
    [x, y, z] ∈ surv3 P.b P.J P.fast P.B := by
  obtain ⟨h1, h2, h3, h4, h5, hF⟩ := node_raw6 R ch P hc hk
  rw [hF] at hkeep ⊢
  exact surv3_complete' _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 x y z hn hx hy hz hkeep

end Gen6.LB

#print axioms Gen6.LB.surv3_complete''
