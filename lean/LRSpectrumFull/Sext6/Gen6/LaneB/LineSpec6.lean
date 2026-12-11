import LRSpectrumFull.Sext6.Gen6.LaneB.ListMatB

/-!
# Lane B, n = 6: value specs of the line-wise (Horner) evaluators of `lineSurv`   (2026-12-10)

Local copies of the pair-value specs (`pv`, `dotI`, `dotP`, `sDot`, `sAddMul`; same statements as lane A's Fast6,
kept local so this file does not depend on Fast6's build state) and new specs for `splitDot`, `lineQ`, `lineBalls`,
`lineUH`, `lineUR`.
-/

namespace Gen6.LB

open Gen6

def pv (x : Nat × Nat) : Int := (x.1 : Int) - x.2

def dotI : List (Nat × Nat) → List (Nat × Nat) → Int
  | x :: xs, b :: bs => pv x * pv b + dotI xs bs
  | _, _ => 0

theorem dotP_spec (xs bs : List (Nat × Nat)) :
    ∃ p n : Nat, (p : Int) - n = dotI xs bs ∧ ∀ {α : Sort _} (k : Nat → Nat → α), dotP xs bs k = k p n := by
  induction xs generalizing bs with
  | nil => exact ⟨0, 0, by cases bs <;> simp [dotI], fun k => by cases bs <;> rfl⟩
  | cons x xs ih =>
    cases bs with
    | nil => exact ⟨0, 0, by simp [dotI], fun k => rfl⟩
    | cons b bs =>
      obtain ⟨p, n, hv, he⟩ := ih bs
      refine ⟨p + (x.1 * b.1 + x.2 * b.2), n + (x.1 * b.2 + x.2 * b.1), ?_, fun k => ?_⟩
      · simp only [dotI, pv]; push_cast; rw [← hv]; ring
      · simp only [dotP]; rw [he]; simp only [force_eq]; rfl

theorem sDot_spec (xs bs : List (Nat × Nat)) :
    ∃ p n : Nat, (p : Int) - n = dotI xs bs ∧ ∀ {α : Sort _} (k : Nat → Nat → α), sDot xs bs k = k p n := by
  induction xs generalizing bs with
  | nil => exact ⟨0, 0, by cases bs <;> simp [dotI], fun k => by cases bs <;> rfl⟩
  | cons x xs ih =>
    cases bs with
    | nil => exact ⟨0, 0, by simp [dotI], fun k => rfl⟩
    | cons b bs =>
      obtain ⟨p, n, hv, he⟩ := ih bs
      refine ⟨p + (x.1 * b.1 + x.2 * b.2), n + (x.1 * b.2 + x.2 * b.1), ?_, fun k => ?_⟩
      · simp only [dotI, pv]; push_cast; rw [← hv]; ring
      · simp only [sDot]; rw [he]; simp only [force_eq]; rfl

theorem sAddMul_eq {α : Sort _} (a c w : Nat × Nat) (k : Nat → Nat → α) :
    sAddMul a c w k = k (a.1 + (c.1 * w.1 + c.2 * w.2)) (a.2 + (c.1 * w.2 + c.2 * w.1)) := by
  simp only [sAddMul, force_eq]; rfl

theorem pv_sAddMul (a c w : Nat × Nat) :
    ((a.1 + (c.1 * w.1 + c.2 * w.2) : Nat) : Int) - ((a.2 + (c.1 * w.2 + c.2 * w.1) : Nat) : Int) =
      pv a + pv c * pv w := by
  simp only [pv]; push_cast; ring

/-- `dotI` of a 2-prefix extended by `w`, against a 3-vector -/
theorem dotI_snoc (p : List (Nat × Nat)) (hp : p.length = 2) (w : Nat × Nat) (v : List (Nat × Nat))
    (hv : v.length = 3) : dotI (p ++ [w]) v = dotI p v + pv w * pv (v.getD p.length (0, 0)) := by
  obtain ⟨p0, p1, rfl⟩ := List.length_eq_two.1 hp
  obtain ⟨v0, v1, v2, rfl⟩ := List.length_eq_three.1 hv
  simp [dotI]; ring

theorem splitDot_spec (p v : List (Nat × Nat)) :
    ∃ sp sn : Nat, (sp : Int) - sn = dotI p v ∧ ∀ {α : Sort _} (k : Nat → Nat → Nat → Nat → α),
      splitDot p v k = k sp sn (v.getD p.length (0, 0)).1 (v.getD p.length (0, 0)).2 := by
  obtain ⟨sp, sn, hv, he⟩ := dotP_spec p v
  exact ⟨sp, sn, hv, fun k => by simp only [splitDot]; rw [he]⟩

/-- `quadI`: integer value of the adjT form at a class -/
def quadI (c : List (Nat × Nat)) : List (Nat × Nat × Nat × Nat) → Int
  | [] => 0
  | t :: ts => ((t.1 : Int) - t.2.1) * pv (c.getD t.2.2.1 (0, 0)) * pv (c.getD t.2.2.2 (0, 0)) + quadI c ts

theorem quadP_spec (c : List (Nat × Nat)) (ts : List (Nat × Nat × Nat × Nat)) :
    ∃ p n : Nat, (p : Int) - n = quadI c ts ∧ ∀ {α : Sort _} (k : Nat → Nat → α), quadP c ts k = k p n := by
  induction ts with
  | nil => exact ⟨0, 0, by simp [quadI], fun k => rfl⟩
  | cons t ts ih =>
    set ci := c.getD t.2.2.1 (0, 0) with hci
    set cj := c.getD t.2.2.2 (0, 0) with hcj
    obtain ⟨p, n, hv, he⟩ := ih
    refine ⟨p + ((t.1 * ci.1 + t.2.1 * ci.2) * cj.1 + (t.1 * ci.2 + t.2.1 * ci.1) * cj.2),
      n + ((t.1 * ci.1 + t.2.1 * ci.2) * cj.2 + (t.1 * ci.2 + t.2.1 * ci.1) * cj.1), ?_, fun k => ?_⟩
    · simp only [quadI, pv, ← hci, ← hcj]; push_cast; rw [← hv]; ring
    · simp only [quadP]; rw [he]; simp only [term, force_eq]; rfl

/-- `lineQ` at `last = 2` for terms `i ≤ j ≤ 2`: `C + B w + A w² = quadI (p ++ [w])` (values). -/
theorem lineQ_spec (p : List (Nat × Nat)) (hp : p.length = 2) (ts : List (Nat × Nat × Nat × Nat))
    (hts : ∀ t ∈ ts, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ 2) :
    ∃ Cp Cn Bp Bn Ap An : Nat, (∀ {α : Sort _} (k : Nat → Nat → Nat → Nat → Nat → Nat → α),
      lineQ 2 p ts k = k Cp Cn Bp Bn Ap An) ∧
      ∀ w : Nat × Nat, quadI (p ++ [w]) ts =
        ((Cp : Int) - Cn) + ((Bp : Int) - Bn) * pv w + ((Ap : Int) - An) * pv w * pv w := by
  induction ts with
  | nil => exact ⟨0, 0, 0, 0, 0, 0, fun k => rfl, fun w => by simp [quadI]⟩
  | cons t ts ih =>
    have hts' : ∀ t ∈ ts, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ 2 := fun t' h => hts t' (List.mem_cons_of_mem _ h)
    obtain ⟨hij, hj2⟩ := hts t (List.mem_cons_self ..)
    have hgw : ∀ w : Nat × Nat, (p ++ [w]).getD 2 (0, 0) = w := by
      intro w; obtain ⟨p0, p1, rfl⟩ := List.length_eq_two.1 hp; rfl
    have hgp : ∀ (w : Nat × Nat) (i : Nat), i < 2 → (p ++ [w]).getD i (0, 0) = p.getD i (0, 0) := by
      intro w i hi; obtain ⟨p0, p1, rfl⟩ := List.length_eq_two.1 hp
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    obtain ⟨Cp, Cn, Bp, Bn, Ap, An, he, hv⟩ := ih hts'
    by_cases h1 : t.2.2.2 = 2
    · by_cases h2 : t.2.2.1 = 2
      · refine ⟨Cp, Cn, Bp, Bn, Ap + t.1, An + t.2.1, fun k => ?_, fun w => ?_⟩
        · simp only [lineQ, h1, h2, ↓reduceIte]; rw [he]; simp [force_eq]
        · simp only [quadI]; rw [hv w, h1, h2, hgw]; push_cast; ring
      · set ci := p.getD t.2.2.1 (0, 0)
        refine ⟨Cp, Cn, Bp + (t.1 * ci.1 + t.2.1 * ci.2), Bn + (t.1 * ci.2 + t.2.1 * ci.1), Ap, An, fun k => ?_,
          fun w => ?_⟩
        · simp only [lineQ, h1, h2, ↓reduceIte]; rw [he]; simp only [force_eq]; rfl
        · simp only [quadI]; rw [hv w, h1, hgw, hgp w _ (by omega)]
          simp only [pv, ci]; push_cast; ring
    · set ci := p.getD t.2.2.1 (0, 0)
      set cj := p.getD t.2.2.2 (0, 0)
      refine ⟨Cp + ((t.1 * ci.1 + t.2.1 * ci.2) * cj.1 + (t.1 * ci.2 + t.2.1 * ci.1) * cj.2),
        Cn + ((t.1 * ci.1 + t.2.1 * ci.2) * cj.2 + (t.1 * ci.2 + t.2.1 * ci.1) * cj.1), Bp, Bn, Ap, An,
        fun k => ?_, fun w => ?_⟩
      · simp only [lineQ, h1, ↓reduceIte]; rw [he]; simp only [term, force_eq]; rfl
      · simp only [quadI]; rw [hv w, hgp w _ (by omega), hgp w _ (by omega)]
        simp only [pv, ci, cj]; push_cast; ring

theorem lineBalls_spec (p : List (Nat × Nat)) (bs : List (List (Nat × Nat) × Nat)) :
    ∃ bls : List (Nat × Nat × Nat × Nat), (∀ {α : Sort _} (k : List (Nat × Nat × Nat × Nat) → α),
      lineBalls p bs k = k bls) ∧
      List.Forall₂ (fun (b : List (Nat × Nat) × Nat) (x : Nat × Nat × Nat × Nat) =>
        (x.1 : Int) - x.2.1 = dotI p b.1 ∧ x.2.2.1 = (b.1.getD p.length (0, 0)).1 ∧ x.2.2.2 = b.2) bs bls := by
  induction bs with
  | nil => exact ⟨[], fun k => rfl, List.Forall₂.nil⟩
  | cons b bs ih =>
    obtain ⟨rest, he, hf⟩ := ih
    obtain ⟨sp, sn, hv, hs⟩ := splitDot_spec p b.1
    refine ⟨(sp, sn, (b.1.getD p.length (0, 0)).1, b.2) :: rest, fun k => ?_, List.Forall₂.cons ⟨hv, rfl, rfl⟩ hf⟩
    simp only [lineBalls]; rw [he, hs, force_eq]

theorem lineUH_spec (p : List (Nat × Nat)) (ys : List (List (Nat × Nat))) :
    ∃ hs : List ((Nat × Nat) × (Nat × Nat)), (∀ {α : Sort _} (k : List ((Nat × Nat) × (Nat × Nat)) → α),
      lineUH p ys k = k hs) ∧
      List.Forall₂ (fun (y : List (Nat × Nat)) (h : (Nat × Nat) × (Nat × Nat)) =>
        pv h.1 = dotI p y ∧ h.2 = y.getD p.length (0, 0)) ys hs := by
  induction ys with
  | nil => exact ⟨[], fun k => rfl, List.Forall₂.nil⟩
  | cons y ys ih =>
    obtain ⟨rest, he, hf⟩ := ih
    obtain ⟨sp, sn, hv, hs⟩ := splitDot_spec p y
    refine ⟨((sp, sn), y.getD p.length (0, 0)) :: rest, fun k => ?_, List.Forall₂.cons ⟨hv, rfl⟩ hf⟩
    simp only [lineUH]; rw [he, hs]

theorem lineUR_spec (p : List (Nat × Nat)) (last : Nat) (hb yl : List (Nat × Nat)) (i : Nat)
    (rows : List (List (Nat × Nat))) :
    ∃ rs : List ((Nat × Nat) × (Nat × Nat)), (∀ {α : Sort _} (k : List ((Nat × Nat) × (Nat × Nat)) → α),
      lineUR p last hb yl i rows k = k rs) ∧ rs.length = rows.length ∧
      ∀ m, m < rows.length →
        pv (rs.getD m ((0, 0), (0, 0))).1 = pv (if i + m = last then ((0 : Nat), (0 : Nat)) else p.getD (i + m) (0, 0)) -
          dotI hb (rows.getD m []) ∧
        pv (rs.getD m ((0, 0), (0, 0))).2 = (if i + m = last then 1 else 0) - dotI yl (rows.getD m []) := by
  induction rows generalizing i with
  | nil => exact ⟨[], fun k => rfl, rfl, fun m hm => absurd hm (by simp)⟩
  | cons row rows ih =>
    obtain ⟨rest, he, hl, hf⟩ := ih (i + 1)
    set ci := if i = last then ((0 : Nat), (0 : Nat)) else p.getD i (0, 0) with hci
    set di : Nat := if i = last then 1 else 0 with hdi
    obtain ⟨sp, sn, hv1, hs1⟩ := sDot_spec hb row
    obtain ⟨tp, tn, hv2, hs2⟩ := sDot_spec yl row
    refine ⟨((ci.1 + sn, ci.2 + sp), (di + tn, tp)) :: rest, fun k => ?_, by simp [hl], fun m hm => ?_⟩
    · simp only [lineUR]; rw [he, hs1, hs2]; simp only [force_eq]; rfl
    · rcases m with _ | m
      · simp only [List.getD_cons_zero, Nat.add_zero]
        constructor
        · simp only [pv]; push_cast; rw [← hv1]; ring
        · simp only [pv, hdi]; push_cast; rw [← hv2]; split_ifs <;> push_cast <;> ring
      · have hm' : m < rows.length := by simp at hm; omega
        obtain ⟨a1, a2⟩ := hf m hm'
        simp only [List.getD_cons_succ]
        rw [show i + (m + 1) = i + 1 + m by omega]
        exact ⟨a1, a2⟩

end Gen6.LB

#print axioms Gen6.LB.lineQ_spec
#print axioms Gen6.LB.lineUR_spec
