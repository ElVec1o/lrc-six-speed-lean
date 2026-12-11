import LRSpectrumFull.Sext6.Gen6.LaneB.LineSpec6

/-!
# Lane B, n = 6: pair-level U test `uKeepW` equals `uKeep` on the integer class   (2026-12-10)

Generic lemmas: a list of pairs with values `ys` passes the pair-level sign / monotone-abs tests iff `ys` passes
the integer ones; `foldr`-first-nonzero of `sgnP` is `signFirst` of the values.
-/

namespace Gen6.LB

open Gen6

theorem toI_eq (x : Nat × Nat) : toI x = pv x := by simp [toI, pv, Int.subNatNat_eq_coe]

theorem pv_pair (x : Int) : pv (pos x, neg x) = x := by
  simp only [pv, pos, neg]; omega

theorem all_ge (xs : List (Nat × Nat)) :
    xs.all (fun x => Nat.ble x.2 x.1) = (xs.map pv).all (fun y => decide (0 ≤ y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, List.map_cons, ih]
    congr 1
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]; simp only [pv]; omega

theorem all_le (xs : List (Nat × Nat)) :
    xs.all (fun x => Nat.ble x.1 x.2) = (xs.map pv).all (fun y => decide (y ≤ 0)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, List.map_cons, ih]
    congr 1
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]; simp only [pv]; omega

theorem absP_eq (x : Nat × Nat) : absP x.1 x.2 = (pv x).natAbs := by
  simp only [absP, pv]
  split
  · rename_i h
    rw [Nat.ble_eq] at h
    rw [show (x.1 : Int) - x.2 = ((x.1 - x.2 : Nat) : Int) by omega, Int.natAbs_natCast]; rfl
  · rename_i h
    rw [Nat.ble_eq] at h
    rw [show (x.1 : Int) - x.2 = -((x.2 - x.1 : Nat) : Int) by omega, Int.natAbs_neg, Int.natAbs_natCast]; rfl

theorem nonincN_int : ∀ ys : List Int, uKeepW.nonincN (ys.map Int.natAbs) = nonincAbs ys
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := nonincN_int (b :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [uKeepW.nonincN, nonincAbs, ih]
    congr 1
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

theorem nonincN_eq (xs : List (Nat × Nat)) :
    uKeepW.nonincN (xs.map fun x => absP x.1 x.2) = nonincAbs (xs.map pv) := by
  rw [← nonincN_int, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _; exact absP_eq x

theorem sgnP_eq (x : Nat × Nat) : sgnP x.1 x.2 = if pv x = 0 then 0 else if 0 < pv x then 1 else -1 := by
  simp only [sgnP, pv, Nat.blt_eq]; split_ifs <;> omega

theorem foldr_sgn (xs : List (Nat × Nat)) :
    (xs.map fun x => sgnP x.1 x.2).foldr (fun x acc => if x = 0 then acc else x) 0 = signFirst (xs.map pv) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, signFirst]
    rw [ih, sgnP_eq]
    split_ifs <;> simp_all

/-- `uKeepW` on pairs equals `uKeep` on the integer class, given the values of `hv` (= `hs`) and of the
reduced rows (= `red`). -/
theorem uKeepW_eq (b : List (List Int)) (J : List (Nat × List Int)) (c : List Int)
    (hs : List ((Nat × Nat) × (Nat × Nat))) (rs : List ((Nat × Nat) × (Nat × Nat))) (w : Nat × Nat)
    (hlen : hs.length = J.length)
    (hhs : (hs.map fun h => sAddMul h.1 h.2 w fun p n => (p, n)).map pv = J.map fun q => dot q.2 c)
    (hrs : (rs.map fun r => sAddMul r.1 r.2 w fun p n => (p, n)).map pv =
      (List.range c.length).map fun i =>
        c.getD i 0 - dot (J.map fun q => dot q.2 c) (J.map fun q => (b.getD i []).getD q.1 0)) :
    uKeepW hs rs w = uKeep b J c := by
  have hsg : (rs.map fun r => sAddMul r.1 r.2 w fun p n => sgnP p n) =
      (rs.map fun r => sAddMul r.1 r.2 w fun p n => (p, n)).map fun x => sgnP x.1 x.2 := by
    simp only [List.map_map]; congr 1; funext r; simp only [Function.comp, sAddMul_eq]
  cases J with
  | nil =>
    cases hs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons q J' =>
    cases hs with
    | nil => simp at hlen
    | cons h hs' =>
      unfold uKeepW uKeep
      dsimp only
      rw [hsg, foldr_sgn, hrs, all_ge, all_le, nonincN_eq, hhs]
      set red := (List.range c.length).map fun i =>
        c.getD i 0 - dot ((q :: J').map fun q => dot q.2 c) ((q :: J').map fun q => (b.getD i []).getD q.1 0)
      set H := (q :: J').map fun q => dot q.2 c
      rcases signFirst_cases red with h0 | h1 | h1
      · rw [h0]; simp
      · rw [h1]; simp
      · rw [h1]
        simp only [show (-1 : Int) ≠ 0 by norm_num, show (-1 : Int) ≠ 1 by norm_num, if_false]
        congr 1
        congr 1
        funext y
        simp only [decide_eq_decide]; omega
where
  signFirst_cases (l : List Int) : signFirst l = 0 ∨ signFirst l = 1 ∨ signFirst l = -1 := by
    induction l with
    | nil => simp [signFirst]
    | cons x xs ih =>
      simp only [signFirst]
      split_ifs <;> simp_all

end Gen6.LB

#print axioms Gen6.LB.uKeepW_eq
