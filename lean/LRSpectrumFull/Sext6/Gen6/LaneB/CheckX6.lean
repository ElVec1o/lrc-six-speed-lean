import LRSpectrumFull.Sext6.Gen6.LaneB.UbGen6
import LRSpectrumFull.Sext6.Gen6.LaneB.Extra6

/-!
# Lane B, n = 6: extra index checks (polygon vertex indices, leaf `J` ranges / distinctness)   (2026-12-10)

`leafOK` does not check `L.pp` ranges nor `p.1 < 6` / distinct `p.1` on the leaf `J`. `kidExtra6` collects these
per rep child (descending into depth-3 nodes); it is decided per shard chunk (`kN.all kidExtra6`) without touching the
shard modules. Node `J` needs nothing extra: `node3DataOK` already checks it (`jok_node6`).
-/

namespace Gen6

theorem leafExtra6_sound {L : Leaf} (h : leafExtra6 L = true) :
    (∀ k, k < 4 → L.pp.getD k 0 < L.poly.length) ∧ (∀ p ∈ L.J, p.1 < 6) ∧ (L.J.map Prod.fst).Nodup := by
  simp only [leafExtra6, jokL6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hp⟩, hj, hn⟩ := h
  refine ⟨fun k hk => ?_, hj, hn⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact hp _ (List.getElem_mem _)

theorem kidExtra6_leaf {ch : Child6} (h : kidExtra6 ch = true) {P : Node3} (hk : ch.k = .node P)
    {c : Child3} (hc : c ∈ P.children) {L : Leaf} (hL : c.k = .leaf L) : leafExtra6 L = true := by
  simp only [kidExtra6, hk, List.all_eq_true] at h
  have := h c hc
  simp only [child3Extra6, hL] at this
  exact this

theorem kidExtra6_crit {ch : Child6} (h : kidExtra6 ch = true) {P : Node3} (hk : ch.k = .node P)
    {c : Child3} (hc : c ∈ P.children) {M : List (List Int)} (hM : c.k = .crit M) :
    ∃ r ∈ Gen6L.CritData.crit6, r.bp = M.map (fun row => vecMat row P.b) := by
  simp only [kidExtra6, hk, List.all_eq_true] at h
  have := h c hc
  simp only [child3Extra6, hM, critExtra6, List.any_eq_true, beq_iff_eq] at this
  exact this

/-- leaf `J` is `JOKg6 2` for the leaf rows -/
theorem jok_leaf6 (P : Node3) (c : List Int) (N : Int) (L : Leaf) (hL : leafOK P c N L = true)
    (hx : leafExtra6 L = true) : JOKg6 2 (leafData P.b P.D L).bp L.J := by
  obtain ⟨-, hj, hn⟩ := leafExtra6_sound hx
  simp only [leafOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, and_assoc] at hL
  obtain ⟨-, -, -, -, -, -, hJ, -⟩ := hL
  exact ⟨fun p hp => ⟨(hJ p hp).2, (hJ p hp).1, hj p hp⟩, hn⟩

/-- node `J` is `JOKg6 3` for the node rows (already in `node3DataOK`) -/
theorem jok_node6 (R : Rep6) (c : List Int) (N : Int) (P : Node3) (hP : node3DataOK R c N P = true) :
    JOKg6 3 P.b P.J := by
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, and_assoc] at hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ, hn, -⟩ := hP
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hJ p hp
    exact ⟨h2, h3, h1⟩
  · exact hn

end Gen6

#print axioms Gen6.leafExtra6_sound
#print axioms Gen6.jok_leaf6
#print axioms Gen6.jok_node6
