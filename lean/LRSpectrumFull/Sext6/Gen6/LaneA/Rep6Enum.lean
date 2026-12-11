import LRSpectrumFull.Sext6.Gen6.LaneA.TopSurv6
import LRSpectrumFull.Sext6.Gen6.FableP.Enum

/-!
# Gen6 lane A: rep-level (rank 4) enumeration completeness, integer form   (2026-12-10)

Every normalised integer class `c` of the rep box `R.B` whose pair encoding passes `keepF R.b R.J R.fast`
lies in the slice `survSlice R (x, 0)` of its first coordinate `x ≤ B₀`. Uses `TopSurv6.normRest_complete` /
`fullRest_complete` (with `FShape … 3`) and the `rfl` lemmas of `FableP/Enum`.
-/

namespace Gen6.LB

open Gen6 Gen6.Top

theorem rep_listed (R : Rep6) (hS : FShape R.b R.J R.fast 3) (B0 B1 B2 B3 : Nat)
    (hB : R.B = [B0, B1, B2, B3]) (z y w u : Int) (hn : normT [z, y, w, u])
    (hz : z.natAbs ≤ B0) (hy : y.natAbs ≤ B1) (hw : w.natAbs ≤ B2) (hu : u.natAbs ≤ B3)
    (hk : keepF R.b R.J R.fast ([z, y, w, u].map pp) = true) :
    ∃ x, x < B0 + 1 ∧ [z, y, w, u] ∈ Gen6.survSlice R (x, 0) := by
  have hbox : ∀ i, i < 3 → (([y, w, u] : List Int).getD i 0).natAbs ≤ ([B1, B2, B3] : List Nat).getD i 0 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simpa
  rcases hn with hpos | ⟨rfl, hn'⟩
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [Gen6.Enum.survSlice_pos R z.toNat (by omega) B0 B1 B2 B3 hB]
    have hpz : pp z = (z.toNat, 0) := by simp only [pp, pos, neg]; ext <;> simp <;> omega
    have := fullRest_complete R.b R.J R.fast 3 hS [y, w, u] [(z.toNat, 0)] [B1, B2, B3] (by simp) rfl rfl hbox
      (by simpa [hpz] using hk)
    have ht : toI (z.toNat, 0) = z := by rw [← hpz, toI_pp]
    simpa [ht] using this
  · refine ⟨0, by omega, ?_⟩
    rw [Gen6.Enum.survSlice_zero R B0 B1 B2 B3 hB]
    have hp0 : pp 0 = (0, 0) := rfl
    have := normRest_complete R.b R.J R.fast 3 hS [y, w, u] [(0, 0)] [B1, B2, B3] hn' rfl rfl hbox
      (by simpa [hp0] using hk)
    have ht : toI (0, 0) = 0 := rfl
    simpa [ht] using this

/-- the shape facts of a certified rep header (L = 3) -/
theorem rep_fshape (R : Rep6) (h : repTopOK R = true) : FShape R.b R.J R.fast 3 := by
  simp only [repTopOK, Bool.and_eq_true, forceI_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hd, hballs⟩, -⟩, -, hF⟩ := h
  simp only [repDataOK, adjOKL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hd
  have hb : R.b.length = 4 := by tauto
  have hD : 0 < R.D := by tauto
  have hadj : R.adj.length = 4 := by tauto
  have hab : R.ab = matVec R.adj (matVec R.b R.e) := by tauto
  have hJ : ∀ q ∈ R.J, (q.1 < 6 ∧ vecMat q.2 R.b = unitVec 6 q.1) ∧ q.2.length = 4 := hd.1.1.2
  rw [← hF]
  refine fshape_mkNF _ _ _ _ _ _ _ _ _ 3 (by simp [hab, matVec, hadj]) ?_ hD hb (fun q hq => (hJ q hq).2)
  intro bl hbl
  have := hballs bl hbl
  simp only [ballOK, Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1.1.2, hb]

/-- a listed survivor of a checked rep is a listed child class -/
theorem rep_child (R : Rep6) (cs : List (List Int)) (kids : List Child6) (h : checkRep6 R cs kids = true)
    (x : Nat) (hx : x < R.B.headD 0 + 1) (c : List Int) (hc : c ∈ Gen6.survSlice R (x, 0)) :
    ∃ k ∈ kids, k.c = c ∧ child6OK R k = true := by
  simp only [checkRep6, chunkOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨-, -⟩, hsl⟩, hlen⟩, hmap, hok⟩ := h
  have h1 := hsl x hx
  simp only [sliceOK, beq_iff_eq] at h1
  rw [h1, kidsAt] at hc
  have hcs : c ∈ cs := (List.mem_filter.1 hc).1
  rw [List.drop_zero, hlen, List.take_length] at hmap
  rw [← hmap] at hcs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcs
  exact ⟨k, hk, rfl, hok k hk⟩

end Gen6.LB

#print axioms Gen6.LB.rep_listed
#print axioms Gen6.LB.rep_child
#print axioms Gen6.LB.rep_fshape
