import LRSpectrumFull.Sext6.Gen6.Top6

/-!
# Fable proof seat (2026-12-10): ONE enumeration-completeness induction for all three interior levels

`Top6.normRest` / `Top6.fullRest` (generic in the box length) are, definitionally, also the rep enumeration
(`Gen6.survSlice`, m = 4) and the node enumeration (`Gen6.surv3`, m = 3). So one completeness theorem, by induction
on the box, serves the top node (m = 5), the rep and the node. Core Lean only (no Mathlib).

`LineSpec F keep`: what the line-wise soundness (lane A `LineGen.lineSurv_memG` / lane B `LineEq6.lineSurv_mem`)
provides: a point `w` of the scanned range whose class `p ++ [w]` passes `keep` is in `lineSurv F p ws`.
-/

namespace Gen6.Enum

open Gen6 Gen6.Top

def LineSpec (F : NF) (keep : List (Nat × Nat) → Prop) : Prop :=
  ∀ (p ws : List (Nat × Nat)) (w : Nat × Nat), w ∈ ws → keep (p ++ [w]) →
    (p ++ [w]).map toI ∈ lineSurv F p ws

/-- `c` lies in the box `Bs` (same length, at least one coordinate) -/
inductive InBox : List (Nat × Nat) → List Nat → Prop
  | one {w : Nat × Nat} {Bw : Nat} : w ∈ rangeZP Bw → InBox [w] [Bw]
  | cons {v : Nat × Nat} {B : Nat} {c : List (Nat × Nat)} {Bs : List Nat} :
      v ∈ rangeZP B → InBox c Bs → InBox (v :: c) (B :: Bs)

/-- `c` lies in the box and is normalised: zeros, then a positive entry, then anything -/
inductive NormIn : List (Nat × Nat) → List Nat → Prop
  | one {w : Nat × Nat} {Bw : Nat} : w ∈ rangePP Bw → NormIn [w] [Bw]
  | zero {B : Nat} {c : List (Nat × Nat)} {Bs : List Nat} : NormIn c Bs → NormIn ((0, 0) :: c) (B :: Bs)
  | pos {v : Nat × Nat} {B : Nat} {c : List (Nat × Nat)} {Bs : List Nat} :
      v ∈ rangePP B → InBox c Bs → NormIn (v :: c) (B :: Bs)

theorem InBox.ne_nil {c : List (Nat × Nat)} {Bs : List Nat} (h : InBox c Bs) : ∃ B Bs', Bs = B :: Bs' := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem NormIn.ne_nil {c : List (Nat × Nat)} {Bs : List Nat} (h : NormIn c Bs) : ∃ B Bs', Bs = B :: Bs' := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem snoc_eq (pre : List (Nat × Nat)) (v : Nat × Nat) (c : List (Nat × Nat)) :
    pre ++ v :: c = pre ++ [v] ++ c := by simp

theorem fullRest_complete (F : NF) (keep : List (Nat × Nat) → Prop) (hL : LineSpec F keep)
    {c : List (Nat × Nat)} {Bs : List Nat} (h : InBox c Bs) :
    ∀ pre, keep (pre ++ c) → (pre ++ c).map toI ∈ fullRest F pre Bs := by
  induction h with
  | one hw => intro pre hk; exact hL pre _ _ hw hk
  | @cons v B c Bs hv hc ih =>
    intro pre hk
    obtain ⟨B', Bs', rfl⟩ := hc.ne_nil
    show _ ∈ (rangeZP B).flatMap fun v => fullRest F (pre ++ [v]) (B' :: Bs')
    rw [snoc_eq pre v c] at hk ⊢
    exact List.mem_flatMap.2 ⟨v, hv, ih _ hk⟩

theorem normRest_complete (F : NF) (keep : List (Nat × Nat) → Prop) (hL : LineSpec F keep)
    {c : List (Nat × Nat)} {Bs : List Nat} (h : NormIn c Bs) :
    ∀ pre, keep (pre ++ c) → (pre ++ c).map toI ∈ normRest F pre Bs := by
  induction h with
  | one hw => intro pre hk; exact hL pre _ _ hw hk
  | @zero B c Bs hc ih =>
    intro pre hk
    obtain ⟨B', Bs', rfl⟩ := hc.ne_nil
    show _ ∈ normRest F (pre ++ [(0, 0)]) (B' :: Bs') ++
      (rangePP B).flatMap fun v => fullRest F (pre ++ [v]) (B' :: Bs')
    rw [snoc_eq pre (0, 0) c] at hk ⊢
    exact List.mem_append_left _ (ih _ hk)
  | @pos v B c Bs hv hc =>
    intro pre hk
    obtain ⟨B', Bs', rfl⟩ := hc.ne_nil
    show _ ∈ normRest F (pre ++ [(0, 0)]) (B' :: Bs') ++
      (rangePP B).flatMap fun v => fullRest F (pre ++ [v]) (B' :: Bs')
    rw [snoc_eq pre v c] at hk ⊢
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨v, hv, fullRest_complete F keep hL hc _ hk⟩)

/-! ### the rep (m = 4) and node (m = 3) enumerations ARE `normRest` / `fullRest` -/

theorem surv3_eq (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (B0 B1 B2 : Nat) :
    surv3 b J F [B0, B1, B2] = normRest F [] [B0, B1, B2] := rfl

theorem survSlice_zero (R : Rep6) (B0 B1 B2 B3 : Nat) (hB : R.B = [B0, B1, B2, B3]) :
    Gen6.survSlice R (0, 0) = normRest R.fast [(0, 0)] [B1, B2, B3] := by
  simp only [Gen6.survSlice, hB, and_self, if_true]; rfl

theorem survSlice_pos (R : Rep6) (x : Nat) (hx : x ≠ 0) (B0 B1 B2 B3 : Nat) (hB : R.B = [B0, B1, B2, B3]) :
    Gen6.survSlice R (x, 0) = fullRest R.fast [(x, 0)] [B1, B2, B3] := by
  simp only [Gen6.survSlice, hB, hx, false_and, if_false]; rfl

/-- **Node level (m = 3)**: every normalised box class passing `keep` is a survivor of `surv3`. -/
theorem surv3_complete (b : List (List Int)) (J : List (Nat × List Int)) (F : NF)
    (keep : List (Nat × Nat) → Prop) (hL : LineSpec F keep) (B0 B1 B2 : Nat) (c : List (Nat × Nat))
    (hc : NormIn c [B0, B1, B2]) (hk : keep c) : c.map toI ∈ surv3 b J F [B0, B1, B2] := by
  rw [surv3_eq]; exact normRest_complete F keep hL hc [] hk

/-- **Rep level (m = 4)**: every normalised box class passing `keep` is in the slice of its first coordinate. -/
theorem rep_complete (R : Rep6) (keep : List (Nat × Nat) → Prop) (hL : LineSpec R.fast keep)
    (B0 B1 B2 B3 : Nat) (hB : R.B = [B0, B1, B2, B3]) (c : List (Nat × Nat))
    (hc : NormIn c [B0, B1, B2, B3]) (hk : keep c) :
    ∃ x, x < B0 + 1 ∧ c.map toI ∈ Gen6.survSlice R (x, 0) := by
  cases hc with
  | zero hc' =>
    refine ⟨0, Nat.succ_pos _, ?_⟩
    rw [survSlice_zero R B0 B1 B2 B3 hB]
    exact normRest_complete R.fast keep hL hc' [(0, 0)] hk
  | pos hv hc' =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    refine ⟨i + 1, Nat.succ_lt_succ (List.mem_range.1 hi), ?_⟩
    rw [survSlice_pos R (i + 1) (Nat.succ_ne_zero i) B0 B1 B2 B3 hB]
    exact fullRest_complete R.fast keep hL hc' [(i + 1, 0)] hk

end Gen6.Enum

#print axioms Gen6.Enum.normRest_complete
#print axioms Gen6.Enum.surv3_complete
#print axioms Gen6.Enum.rep_complete
