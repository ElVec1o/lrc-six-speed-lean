import LRSpectrumFull.Sext6.Gen6.LaneB.Surv3Comp6

/-! # Lane B, n = 6: the shape hypotheses of `surv3_complete` hold for `mkNF`   (2026-12-10) -/

namespace Gen6.LB

open Gen6

theorem mkAdjT_shape (adj : List (List Int)) (m : Nat) :
    ∀ t ∈ mkAdjT adj m, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 < m := by
  intro t ht
  simp only [mkAdjT, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
  obtain ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩ := ht
  exact ⟨hij, hj⟩

theorem mkNF_adjT (L : Lvl) adj (ab : List Int) D Dm r balls b J (h : ab.length = 3) :
    ∀ t ∈ (mkNF L adj ab D Dm r balls b J).adjT, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ 2 := by
  intro t ht
  have := mkAdjT_shape adj ab.length t ht
  omega

theorem mkNF_ab (L : Lvl) adj (ab : List Int) D Dm r balls b J (h : ab.length = 3) :
    (mkNF L adj ab D Dm r balls b J).ab.length = 3 := by
  simp [mkNF, h]

theorem mkNF_bs (L : Lvl) adj (ab : List Int) D Dm r (balls : List Ball) b J
    (h : ∀ bl ∈ balls, bl.t.length = 3) :
    ∀ bl ∈ (mkNF L adj ab D Dm r balls b J).bs, bl.1.length = 3 ∧ (bl.1.getD 2 (0, 0)).2 = 0 := by
  intro bl hbl
  simp only [mkNF, List.mem_map] at hbl
  obtain ⟨x, hx, rfl⟩ := hbl
  refine ⟨by simp [h x hx], ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases x.t[2]? with _ | v <;> rfl

theorem mkNF_D (L : Lvl) adj (ab : List Int) (D : Int) Dm r balls b J (h : 0 < D) :
    0 < (mkNF L adj ab D Dm r balls b J).D := by
  simp only [mkNF]; omega

theorem mkNF_uy (L : Lvl) adj ab D Dm r balls b (J : List (Nat × List Int)) :
    (mkNF L adj ab D Dm r balls b J).uy = J.map fun q => q.2.map fun x => (pos x, neg x) := rfl

theorem mkNF_ub (L : Lvl) adj ab D Dm r balls (b : List (List Int)) (J : List (Nat × List Int)) :
    (mkNF L adj ab D Dm r balls b J).ub =
      b.map fun row => J.map fun q => (pos (row.getD q.1 0), neg (row.getD q.1 0)) := rfl

/-- `surv3_complete` for the record built by `mkNF`; only raw-data length/sign facts remain. -/
theorem surv3_complete' (L : Lvl) (adj : List (List Int)) (ab : List Int) (D Dm r : Int) (balls : List Ball)
    (b : List (List Int)) (J : List (Nat × List Int)) (B : List Nat)
    (hab : ab.length = 3) (hballs : ∀ bl ∈ balls, bl.t.length = 3) (hD : 0 < D)
    (hb3 : b.length = 3) (hJ3 : ∀ q ∈ J, q.2.length = 3)
    (x y z : Int) (hn : 0 < x ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y = 0 ∧ 0 < z))
    (hx : x.natAbs ≤ B.getD 0 0) (hy : y.natAbs ≤ B.getD 1 0) (hz : z.natAbs ≤ B.getD 2 0)
    (hk : keepF b J (mkNF L adj ab D Dm r balls b J) [pp x, pp y, pp z] = true) :
    [x, y, z] ∈ surv3 b J (mkNF L adj ab D Dm r balls b J) B :=
  surv3_complete b J _ B (mkNF_adjT L adj ab D Dm r balls b J hab) (mkNF_ab L adj ab D Dm r balls b J hab)
    (mkNF_bs L adj ab D Dm r balls b J hballs) (mkNF_D L adj ab D Dm r balls b J hD)
    (mkNF_uy ..) (mkNF_ub ..) hb3 hJ3 x y z hn hx hy hz hk

end Gen6.LB

#print axioms Gen6.LB.surv3_complete'
