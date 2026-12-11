import LRSpectrumFull.Sext6.Gen6.FastC6

/-!
# Gen6 lane C (2026-12-10): assembly of a representative on the fast path (core Lean only)

From the shard theorems (`top`, rows `xyOKF`, `x0y0OKF`, `chunkTopOKF`, `kidLeavesOK`) to `checkRep6F R cs kids`.
`FastC6Eq` proves `checkRep6F = checkRep6`.
-/

namespace Gen6.AsmF

open Gen6 Gen6.FastC

/-- the `y` values of the rows of slice `x`: `1..B₁` for `x = 0`, `-B₁..B₁` otherwise -/
def rowYs (x B1 : Nat) : List Int := if x = 0 then (List.range B1).map (fun i => ((i + 1 : Nat) : Int)) else rangeZ B1

/-- data check: the listed classes with first coordinate `x` are the concatenation of the row lists -/
def splitRep (x B1 : Nat) (cs : List (List Int)) : Bool :=
  kidsAt cs (x : Int) == (if x = 0 then kidsXY cs 0 0 else []) ++ (rowYs x B1).flatMap (kidsXY cs (x : Int))

theorem fm_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem fm_map {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ) :
    (l.map f).flatMap g = l.flatMap (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatMap_cons, ih]

theorem rangePP_eq (B : Nat) : rangePP B = (List.range B).map (fun i => (pos ((i + 1 : Nat) : Int), neg ((i + 1 : Nat) : Int))) := by
  simp only [rangePP]
  apply List.map_congr_left
  intro i _
  simp only [pos, neg, Prod.mk.injEq]
  constructor <;> omega

theorem rangeZP_eq (B : Nat) : rangeZP B = (rangeZ B).map (fun y => (pos y, neg y)) := by
  simp only [rangeZP, rangeZ, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, pos, neg, Prod.mk.injEq]
  constructor <;> omega

/-- the slice is the `x0y0` part (for `x = 0`) followed by its rows -/
theorem survSliceF_rows (R : Rep6) (x B0 B1 B2 B3 : Nat) (hB : R.B = [B0, B1, B2, B3]) :
    survSliceF R (x, 0) = (if x = 0 then survX0Y0F R else []) ++
      (rowYs x B1).flatMap (fun y => survXYF R (x, 0) (pos y, neg y)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [survSliceF, and_self, if_true, rowYs, survX0Y0F, survXYF, hB, List.getD_cons_succ,
      List.getD_cons_zero, List.append_assoc, fm_map, rangePP_eq B1]
  · have hx' : ¬ (x = 0 ∧ (0 : Nat) = 0) := by omega
    simp only [survSliceF, hx', hx, false_and, if_false, rowYs, List.nil_append, survXYF, hB, List.getD_cons_succ,
      List.getD_cons_zero, fm_map, rangeZP_eq B1]

theorem slice_of_xy (R : Rep6) (cs : List (List Int)) (x : Nat) (B0 B1 B2 B3 : Nat)
    (hB : R.B = [B0, B1, B2, B3])
    (h0 : x = 0 → x0y0OKF R cs = true)
    (hrows : (rowYs x B1).all (xyOKF R cs x) = true)
    (hsplit : splitRep x B1 cs = true) : sliceOKF R cs x = true := by
  simp only [splitRep, beq_iff_eq] at hsplit
  simp only [List.all_eq_true, xyOKF, beq_iff_eq] at hrows
  simp only [sliceOKF, beq_iff_eq, hsplit, survSliceF_rows R x B0 B1 B2 B3 hB]
  congr 1
  · by_cases hx : x = 0
    · subst hx; have := h0 rfl; simp only [x0y0OKF, beq_iff_eq] at this; simp [this]
    · simp [hx]
  · exact fm_congr (fun y hy => hrows y hy)

/-! ### lists from consecutive pieces -/

/-- pieces `(a, len)` cover `[s, n)` consecutively -/
def coverFrom : Nat → Nat → List (Nat × Nat) → Bool
  | s, n, [] => decide (n ≤ s)
  | s, n, p :: ps => p.1 == s && coverFrom (s + p.2) n ps

theorem all_from {α : Type} (f : α → Bool) (l : List α) :
    ∀ (s : Nat) (ps : List (Nat × Nat)), coverFrom s l.length ps = true →
      (ps.all fun p => ((l.drop p.1).take p.2).all f) = true → (l.drop s).all f = true := by
  intro s ps
  induction ps generalizing s with
  | nil =>
    intro hc _
    simp only [coverFrom, decide_eq_true_eq] at hc
    rw [List.drop_eq_nil_of_le hc]; rfl
  | cons p ps ih =>
    intro hc ha
    simp only [coverFrom, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨hp, hc⟩ := hc
    have h2 := ih (s + p.2) hc ha.2
    rw [hp] at ha
    have : l.drop s = (l.drop s).take p.2 ++ (l.drop s).drop p.2 := (List.take_append_drop _ _).symm
    rw [this, List.all_append, ha.1, List.drop_drop]
    simp only [Bool.true_and]
    first | exact h2 | (rw [Nat.add_comm]; exact h2)

theorem all_pieces {α : Type} (f : α → Bool) (l : List α) (ps : List (Nat × Nat))
    (hc : coverFrom 0 l.length ps = true) (ha : (ps.all fun p => ((l.drop p.1).take p.2).all f) = true) :
    l.all f = true := by
  have := all_from f l 0 ps hc ha
  simpa using this

/-! ### chunks (top) -/

theorem child6OKF_of_top (R : Rep6) (ch : Child6) (ht : child6TopOKF R ch = true)
    (hl : ∀ P, ch.k = .node P → P.children.all (child3OK P) = true) : child6OKF R ch = true := by
  rcases ch with ⟨c, k⟩
  cases k with
  | dead tau => simpa [child6TopOKF, child6OKF] using ht
  | nadm M => simpa [child6TopOKF, child6OKF] using ht
  | node P =>
    have := hl P rfl
    simp only [child6TopOKF, child6OKF, node3OKF, Bool.and_eq_true, forceI_eq] at ht ⊢
    exact ⟨ht.1, ⟨ht.2.1, ht.2.2⟩, this⟩

/-- the leaf pieces of node `i` of `kids` -/
theorem node_all_of_pieces (kids : List Child6) (i : Nat) (P : Node3) (c : List Int)
    (hi : kids[i]? = some ⟨c, .node P⟩) (ps : List (Nat × Nat))
    (hc : coverFrom 0 P.children.length ps = true)
    (ha : (ps.all fun p => kidLeavesOK kids i p.1 p.2) = true) : P.children.all (child3OK P) = true := by
  apply all_pieces _ _ ps hc
  simp only [List.all_eq_true] at ha ⊢
  intro p hp
  have := ha p hp
  simpa [kidLeavesOK, hi] using this

theorem chunkOKF_of_top (R : Rep6) (cs : List (List Int)) (a : Nat) (kids : List Child6)
    (ht : chunkTopOKF R cs a kids = true)
    (hl : ∀ (i : Nat) (c : List Int) (P : Node3), kids[i]? = some ⟨c, .node P⟩ → P.children.all (child3OK P) = true) :
    chunkOKF R cs a kids = true := by
  simp only [chunkTopOKF, chunkOKF, Bool.and_eq_true, List.all_eq_true] at ht ⊢
  refine ⟨ht.1, fun ch hch => child6OKF_of_top R ch (ht.2 ch hch) ?_⟩
  intro P hP
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hch
  rcases ch with ⟨c, k⟩
  simp only at hP
  subst hP
  exact hl i c P hi


/-- leaf pieces `(i, a, len)` cover the children of every depth-3 node of `kids` -/
def coverAll (kids : List Child6) (pcs : List (Nat × Nat × Nat)) : Bool :=
  (List.range kids.length).all fun i =>
    match kids[i]? with
    | some ⟨_, .node P⟩ => coverFrom 0 P.children.length ((pcs.filter (·.1 == i)).map (fun p => (p.2.1, p.2.2)))
    | _ => true

theorem chunkOKF_of_pieces (R : Rep6) (cs : List (List Int)) (a : Nat) (kids : List Child6)
    (pcs : List (Nat × Nat × Nat)) (ht : chunkTopOKF R cs a kids = true) (hcov : coverAll kids pcs = true)
    (ha : pcs.all (fun p => kidLeavesOK kids p.1 p.2.1 p.2.2) = true) : chunkOKF R cs a kids = true := by
  apply chunkOKF_of_top R cs a kids ht
  intro i c P hi
  have hlt : i < kids.length := by
    rcases (List.getElem?_eq_some_iff.mp hi) with ⟨h, _⟩; exact h
  simp only [coverAll, List.all_eq_true, List.mem_range] at hcov
  have hc := hcov i hlt
  rw [hi] at hc
  apply node_all_of_pieces kids i P c hi _ hc
  simp only [List.all_eq_true, List.mem_map, List.mem_filter, beq_iff_eq] at ha ⊢
  rintro q ⟨p, ⟨hp, hpi⟩, rfl⟩
  have := ha p hp
  rw [hpi] at this
  exact this


theorem chunkOKF_append (R : Rep6) (cs : List (List Int)) (a : Nat) (k1 k2 : List Child6)
    (h1 : chunkOKF R cs a k1 = true) (h2 : chunkOKF R cs (a + k1.length) k2 = true) :
    chunkOKF R cs a (k1 ++ k2) = true := by
  simp only [chunkOKF, Bool.and_eq_true, beq_iff_eq, List.all_append] at h1 h2 ⊢
  refine ⟨?_, h1.2, h2.2⟩
  rw [List.map_append, h1.1, h2.1, List.length_append]
  have hl : ((cs.drop a).take k1.length).length = k1.length := by
    rw [← h1.1, List.length_map]
  rw [List.take_add, List.drop_drop, Nat.add_comm a]

/-! ### the whole rep -/

theorem checkRep6F_of (R : Rep6) (cs : List (List Int)) (kids : List Child6)
    (htop : (repTopOK R && kidsShapeOK R cs) = true)
    (hsl : (List.range (R.B.headD 0 + 1)).all (sliceOKF R cs) = true)
    (hlen : kids.length = cs.length) (hch : chunkOKF R cs 0 kids = true) : checkRep6F R cs kids = true := by
  simp only [checkRep6F, Bool.and_eq_true] at htop ⊢
  exact ⟨⟨⟨⟨htop.1, htop.2⟩, hsl⟩, by simp [hlen]⟩, hch⟩

end Gen6.AsmF
