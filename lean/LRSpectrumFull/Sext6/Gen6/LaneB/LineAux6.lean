import LRSpectrumFull.Sext6.Gen6.LaneB.LineU6

/-! # Lane B, n = 6: auxiliary value lemmas for the line-wise checker   (2026-12-10) -/

namespace Gen6.LB

open Gen6

/-- `distP` depends only on the value `p - n` (for `M > 0`) -/
theorem distP_congr (p n p' n' M : Nat) (hM : 0 < M) (h : (p : Int) - n = (p' : Int) - n') :
    distP p n M = distP p' n' M := by
  have key : ∀ a b : Nat, (((a + b * (M - 1)) % M : Nat) : Int) = ((a : Int) - b) % M := by
    intro a b
    rw [Int.natCast_mod]
    have : ((a + b * (M - 1) : Nat) : Int) = ((a : Int) - b) + b * M := by
      push_cast [Nat.cast_sub (show 1 ≤ M by omega)]; ring
    rw [this, Int.add_mul_emod_self_right]
  have e : (p + n * (M - 1)) % M = (p' + n' * (M - 1)) % M := by
    have := (key p n).trans ((congrArg (· % (M : Int)) h).trans (key p' n').symm)
    exact_mod_cast this
  have e' : (p + n * (M - 1)).mod M = (p' + n' * (M - 1)).mod M := e
  simp only [distP, force_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [e']

theorem all_forall₂ {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2)
    (f : α → Bool) (g : β → Bool) (hfg : ∀ a b, R a b → f a = g b) : l1.all f = l2.all g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp only [List.all_cons, hfg _ _ hr, ih]

theorem map_forall₂ {α β γ : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2)
    (f : α → γ) (g : β → γ) (hfg : ∀ a b, R a b → f a = g b) : l1.map f = l2.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp only [List.map_cons, hfg _ _ hr, ih]

theorem forall₂_length {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2) :
    l1.length = l2.length := h.length_eq

/-- pair dot against an integer vector encoded as pairs -/
theorem dotI_pairs : ∀ (c : List (Nat × Nat)) (y : List Int),
    dotI c (y.map fun x => (pos x, neg x)) = dot y (c.map toI)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: c, a :: y => by
    simp only [List.map_cons, dotI, dot, pv_pair, toI_eq]
    rw [dotI_pairs c y]; ring

/-- combining two pair dots with a weight -/
theorem dotI_comb : ∀ (hs : List ((Nat × Nat) × (Nat × Nat))) (row : List (Nat × Nat)) (x : Int),
    dotI (hs.map (·.1)) row + x * dotI (hs.map (·.2)) row =
      dot (hs.map fun h => pv h.1 + pv h.2 * x) (row.map pv)
  | [], _, _ => by simp [dotI, dot]
  | _ :: _, [], _ => by simp [dotI, dot]
  | h :: hs, r :: row, x => by
    simp only [List.map_cons, dotI, dot]
    have := dotI_comb hs row x
    rw [← this]; ring

theorem gcdP_snoc (p : List (Nat × Nat)) (w : Nat × Nat) : gcdP (p ++ [w]) = Nat.gcd (gcdP p) (w.1 + w.2) := by
  simp [gcdP, List.foldl_append]

end Gen6.LB

#print axioms Gen6.LB.distP_congr
#print axioms Gen6.LB.dotI_comb
