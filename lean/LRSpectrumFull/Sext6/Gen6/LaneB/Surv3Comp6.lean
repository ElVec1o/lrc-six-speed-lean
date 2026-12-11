import LRSpectrumFull.Sext6.Gen6.LaneB.LineEq6

/-!
# Lane B, n = 6: completeness of `surv3` (node level)   (2026-12-10)

`surv3_complete`: a normalised integer class `[x, y, z]` in the node box `|x| ≤ B₀, |y| ≤ B₁, |z| ≤ B₂` whose
canonical pair encoding passes `keepF` is listed by `surv3`.
-/

namespace Gen6.LB

open Gen6

def pp (x : Int) : Nat × Nat := (pos x, neg x)

theorem toI_pp (x : Int) : toI (pp x) = x := by rw [toI_eq]; exact pv_pair x

theorem pp_canon (x : Int) : (pp x).1 = 0 ∨ (pp x).2 = 0 := by
  simp only [pp, pos, neg]; omega

theorem mem_rangeZP (B : Nat) (z : Int) (hz : z.natAbs ≤ B) : pp z ∈ rangeZP B := by
  simp only [rangeZP, List.mem_map, List.mem_range]
  refine ⟨(z + B).toNat, by omega, ?_⟩
  simp only [pp, pos, neg, Prod.mk.injEq]; omega

theorem mem_rangePP (B : Nat) (z : Int) (h0 : 0 < z) (hz : z.natAbs ≤ B) : pp z ∈ rangePP B := by
  simp only [rangePP, List.mem_map, List.mem_range]
  refine ⟨(z - 1).toNat, by omega, ?_⟩
  simp only [pp, pos, neg, Prod.mk.injEq]; omega

theorem pp_zero : pp 0 = (0, 0) := rfl

theorem toI_00 : toI ((0 : Nat), (0 : Nat)) = 0 := rfl

theorem surv3_complete (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (B : List Nat)
    (hts : ∀ t ∈ F.adjT, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ 2)
    (hab : F.ab.length = 3)
    (hbs : ∀ bl ∈ F.bs, bl.1.length = 3 ∧ (bl.1.getD 2 (0, 0)).2 = 0)
    (hD : 0 < F.D)
    (hUy : F.uy = J.map fun q => q.2.map fun x => (pos x, neg x))
    (hUb : F.ub = b.map fun row => J.map fun q => (pos (row.getD q.1 0), neg (row.getD q.1 0)))
    (hb3 : b.length = 3) (hJ3 : ∀ q ∈ J, q.2.length = 3)
    (x y z : Int) (hn : 0 < x ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y = 0 ∧ 0 < z))
    (hx : x.natAbs ≤ B.getD 0 0) (hy : y.natAbs ≤ B.getD 1 0) (hz : z.natAbs ≤ B.getD 2 0)
    (hk : keepF b J F [pp x, pp y, pp z] = true) :
    [x, y, z] ∈ surv3 b J F B := by
  have L := fun (p : List (Nat × Nat)) (hp : p.length = 2) (ws : List (Nat × Nat)) (w : Nat × Nat) (hw : w ∈ ws)
      (hc : w.1 = 0 ∨ w.2 = 0) (hk : keepF b J F (p ++ [w]) = true) =>
    lineSurv_mem b J F p hp hts hab hbs hD hUy hUb hb3 hJ3 ws w hw hc hk
  have e : ∀ p : List Int, p.length = 2 → (p.map pp).map toI ++ [toI (pp z)] = p ++ [z] := by
    intro p _; simp [List.map_map, Function.comp_def, toI_pp]
  simp only [surv3, List.mem_append, List.mem_flatMap]
  rcases hn with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · right
    refine ⟨pp x, mem_rangePP _ _ h hx, pp y, mem_rangeZP _ _ hy, ?_⟩
    have := L [pp x, pp y] rfl _ (pp z) (mem_rangeZP _ _ hz) (pp_canon z) hk
    simpa [toI_pp] using this
  · left; right
    refine ⟨pp y, mem_rangePP _ _ h hy, ?_⟩
    have := L [(0, 0), pp y] rfl _ (pp z) (mem_rangeZP _ _ hz) (pp_canon z) hk
    simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, toI_pp, toI_00] using this
  · left; left
    have := L [(0, 0), (0, 0)] rfl _ (pp z) (mem_rangePP _ _ h hz) (pp_canon z) hk
    simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, toI_pp, toI_00] using this

end Gen6.LB

#print axioms Gen6.LB.surv3_complete
