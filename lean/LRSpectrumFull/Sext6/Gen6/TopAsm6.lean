import LRSpectrumFull.Sext6.Gen6.Top6

/-!
# Gen6 lane C: assembly of the depth-1 slice from its rows (2026-12-10)

`sliceOK T (x, 0) g` follows from `rowOK T (x, 0) y g` for every row `y` of the slice, plus the data check
`splitOK` that the listed classes are exactly the concatenation of their row filters.
-/

namespace Gen6.Top

open Gen6

/-- the rows of slice `x ≥ 0`: `y ∈ [0, B₁]` for `x = 0`, `y ∈ [-B₁, B₁]` otherwise -/
def rowsOf (x B1 : Nat) : List (Nat × Nat) := if x = 0 then (0, 0) :: rangePP B1 else rangeZP B1

/-- the listed classes of slice `x` are the concatenation of their row filters -/
def splitOK (x B1 : Nat) (g : List TChild) : Bool :=
  g.map (·.c) == (rowsOf x B1).flatMap fun y => (g.map (·.c)).filter fun c => (c.drop 1).headD 0 == toI y

theorem fm_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem slice_of_rows (T : TNode) (x : Nat) (g : List TChild) (B0 B1 B2 B3 B4 : Nat)
    (hbox : T.box = [B0, B1, B2, B3, B4])
    (hrows : (rowsOf x B1).all (fun y => rowOK T (x, 0) y g) = true)
    (hsplit : splitOK x B1 g = true) : sliceOK T (x, 0) g = true := by
  simp only [splitOK, beq_iff_eq] at hsplit
  simp only [List.all_eq_true, rowOK, beq_iff_eq] at hrows
  simp only [sliceOK, survSlice, beq_iff_eq, hbox, List.tail_cons, Nat.lt_irrefl, if_false]
  rw [hsplit]
  by_cases hx : x = 0
  · subst hx
    simp only [rowsOf, if_true] at hrows ⊢
    rw [normRest]
    have h0 := hrows (0, 0) (by simp)
    simp only [survRow, and_self, if_true, hbox, List.tail_cons] at h0
    rw [List.flatMap_cons, ← h0]
    congr 1
    apply fm_congr
    intro v hv
    have := hrows v (List.mem_cons_of_mem _ hv)
    have hv1 : ¬ (v.1 = 0 ∧ v.2 = 0) := by
      simp only [rangePP, List.mem_map, List.mem_range] at hv
      obtain ⟨i, -, rfl⟩ := hv; simp
    simp only [survRow, hbox, List.tail_cons, true_and, hv1, if_false] at this
    rw [← this]; rfl
    exact List.cons_ne_nil _ _
  · simp only [rowsOf, hx, if_false] at hrows ⊢
    rw [fullRest]
    apply fm_congr
    intro v hv
    have := hrows v hv
    simp only [survRow, hbox, List.tail_cons, hx, false_and, if_false] at this
    rw [← this]; rfl
    exact List.cons_ne_nil _ _

end Gen6.Top
