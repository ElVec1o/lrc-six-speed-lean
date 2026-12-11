import LRSpectrumFull.Sext6.Gen6.FastC6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gen6 lane C (2026-12-10): the fast line path equals `lineSurv`

`lineSurvF F p K 0 = lineSurv F p (rangeZP K)` and `lineSurvF F p K (K+1) = lineSurv F p (rangePP K)`, hence
`checkRep6F = checkRep6`. Ingredients: continuation eta lemmas (the lazy line record `mkL` is the forced one),
`keepQ = keepL`, the point lists, and the cut: points left of `lo` / right of `hi` are out of the ellipsoid
(certified end point + slope + convexity), points of the hole fail (R) (certified ends + convexity + positivity).
-/

namespace Gen6.FastC

open Gen6

/-! ### continuation eta lemmas -/

theorem dotP_eta {α : Type} (xs bs : List (Nat × Nat)) (k : Nat → Nat → α) :
    dotP xs bs k = k (dotPr xs bs).1 (dotPr xs bs).2 := by
  induction xs generalizing α bs k with
  | nil => cases bs <;> rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [dotPr, dotP]
      rw [ih bs, ih bs]
      simp only [force_eq]

theorem splitDot_eta {α : Type} (p v : List (Nat × Nat)) (k : Nat → Nat → Nat → Nat → α) :
    splitDot p v k = k (dotPr p v).1 (dotPr p v).2 (v.getD p.length (0, 0)).1 (v.getD p.length (0, 0)).2 := by
  unfold splitDot; rw [dotP_eta]

theorem lineBalls_eta {α : Type} (p : List (Nat × Nat)) (bs : List (List (Nat × Nat) × Nat))
    (k : List (Nat × Nat × Nat × Nat) → α) :
    lineBalls p bs k = k (bs.map (fun b => ((dotPr p b.1).1, (dotPr p b.1).2, (b.1.getD p.length (0, 0)).1, b.2))) := by
  induction bs generalizing α k with
  | nil => rfl
  | cons b bs ih =>
    simp only [lineBalls]
    rw [ih]
    simp only [splitDot_eta, force_eq, List.map_cons]

theorem lineUH_eta {α : Type} (p : List (Nat × Nat)) (ys : List (List (Nat × Nat)))
    (k : List ((Nat × Nat) × (Nat × Nat)) → α) : lineUH p ys k = k (lineUH p ys (fun h => h)) := by
  induction ys generalizing α k with
  | nil => rfl
  | cons y ys ih =>
    simp only [lineUH]
    rw [ih, ih (fun rest => splitDot p y fun hp hn lp ln => ((hp, hn), (lp, ln)) :: rest)]
    simp only [splitDot_eta]

/-- `sDot` evaluated to a pair (named, so that the eta lemma does not loop in `simp`) -/
def sDotV (xs bs : List (Nat × Nat)) : Nat × Nat := sDot xs bs Prod.mk

theorem sDot_eta {α : Type} (xs bs : List (Nat × Nat)) (k : Nat → Nat → α) :
    sDot xs bs k = k (sDotV xs bs).1 (sDotV xs bs).2 := by
  induction xs generalizing α bs k with
  | nil => cases bs <;> rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [sDotV, sDot]
      rw [ih bs]
      conv_rhs => rw [ih bs]
      simp only [force_eq]

theorem lineUR_eta {α : Type} (p : List (Nat × Nat)) (last : Nat) (hb yl : List (Nat × Nat)) (i : Nat)
    (rows : List (List (Nat × Nat))) (k : List ((Nat × Nat) × (Nat × Nat)) → α) :
    lineUR p last hb yl i rows k = k (lineUR p last hb yl i rows (fun r => r)) := by
  induction rows generalizing α i k with
  | nil => rfl
  | cons row rows ih =>
    simp only [lineUR, sDot_eta, force_eq]
    rw [ih]
    conv_rhs => rw [ih]

/-- the six line coefficients -/
def lq (last : Nat) (p : List (Nat × Nat)) (ts : List (Nat × Nat × Nat × Nat)) : Nat × Nat × Nat × Nat × Nat × Nat :=
  lineQ last p ts fun a b c d e f => (a, b, c, d, e, f)

theorem term_eta {α : Type} (ap an up un vp vn : Nat) (k : Nat → Nat → α) :
    term ap an up un vp vn k = k (term ap an up un vp vn Prod.mk).1 (term ap an up un vp vn Prod.mk).2 := by
  simp only [term, force_eq]

theorem lineQ_eta {α : Type} (last : Nat) (p : List (Nat × Nat)) (ts : List (Nat × Nat × Nat × Nat))
    (k : Nat → Nat → Nat → Nat → Nat → Nat → α) :
    lineQ last p ts k = k (lq last p ts).1 (lq last p ts).2.1 (lq last p ts).2.2.1 (lq last p ts).2.2.2.1
      (lq last p ts).2.2.2.2.1 (lq last p ts).2.2.2.2.2 := by
  induction ts generalizing α k with
  | nil => rfl
  | cons t ts ih =>
    simp only [lq, lineQ]
    rw [ih, ih]
    split_ifs <;> simp only [term, force_eq]

/-! ### `lineSurv` with the lazy line record -/

theorem lineSurv_mkL (F : NF) (p ws : List (Nat × Nat)) :
    lineSurv F p ws = lineSurv.lineOut p (ws.filter fun w =>
      keepL (mkL F p (lq p.length p F.adjT).1 (lq p.length p F.adjT).2.1 (lq p.length p F.adjT).2.2.1
        (lq p.length p F.adjT).2.2.2.1 (lq p.length p F.adjT).2.2.2.2.1 (lq p.length p F.adjT).2.2.2.2.2) w) := by
  unfold lineSurv
  simp only [force_eq]
  rw [lineQ_eta]
  try simp only [force_eq]
  rw [splitDot_eta, lineBalls_eta, lineUH_eta, lineUR_eta]
  rfl

/-! ### `keepQ = keepL` -/

theorem minN_eq (a b : Nat) : minN a b = Nat.min a b := by
  simp only [minN, Nat.sub_eq, Nat.min_def]; split <;> omega

theorem distQ_eq (p n M : Nat) : distQ p n M = distP p n M := by
  simp only [distQ, distP, force_eq, minN_eq]

theorem keepQ_eq (L : LC) (wp wn : Nat) : keepQ L wp wn = keepL L (wp, wn) := by
  unfold keepQ keepNN keepM keepL kw0 kw1 kwA kwW kwNp kwNn kwN kwR1 kwR2 kwR3 kwR4 kwS
  unfold sSurvQ sSurvW
  simp only [force_eq, distQ_eq, Nat.pow_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_two, Bool.and_assoc]

/-! ### point lists -/

def pt (K z : Nat) : Nat × Nat := (z - K, K - z)

theorem wsOf_eq (K a b : Nat) : wsOf K a b = (List.range (b - a)).map (fun i => pt K (a + i)) := rfl

theorem wsOf_split (K a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : wsOf K a c = wsOf K a b ++ wsOf K b c := by
  simp only [wsOf_eq]
  rw [show c - a = (b - a) + (c - b) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, pt]
  congr 1 <;> omega

theorem rangeZP_wsOf (K : Nat) : rangeZP K = wsOf K 0 (2 * K + 1) := by
  simp only [rangeZP, wsOf_eq, Nat.sub_zero, pt, Nat.zero_add]

theorem rangePP_wsOf (K : Nat) : rangePP K = wsOf K (K + 1) (2 * K + 1) := by
  simp only [rangePP, wsOf_eq, pt]
  rw [show 2 * K + 1 - (K + 1) = K by omega]
  apply List.map_congr_left
  intro i _
  simp only [Prod.mk.injEq]; constructor <;> omega

theorem mem_wsOf {K a b : Nat} {w : Nat × Nat} : w ∈ wsOf K a b ↔ ∃ z, a ≤ z ∧ z < b ∧ w = pt K z := by
  simp only [wsOf_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨a + i, by omega, by omega, rfl⟩
  · rintro ⟨z, h1, h2, rfl⟩; exact ⟨z - a, by omega, by congr 1; omega⟩

theorem filter_nil_of {α : Type} (l : List α) (f : α → Bool) (h : ∀ x ∈ l, f x = false) : l.filter f = [] := by
  rw [List.filter_eq_nil_iff]; intro x hx; simp [h x hx]

/-! ### the line quadratic in integers -/

/-- value of the shifted pair quadratic: `nP Cp Bp Bn Ap K z - nP Cn Bn Bp An K z = C + B t + A t²`, `t = z - K` -/
theorem nP_val (Cp Cn Bp Bn Ap An K z : Nat) :
    ((nP Cp Bp Bn Ap K z : Nat) : Int) - (nP Cn Bn Bp An K z : Nat) =
      ((Cp : Int) - Cn) + ((Bp : Int) - Bn) * ((z : Int) - K) + ((Ap : Int) - An) * (((z : Int) - K) * ((z : Int) - K)) := by
  simp only [nP, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq, Nat.pow_two]
  rcases le_total z K with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    have : ((K - z : Nat) : Int) = K - z := by omega
    push_cast [this]; ring
  · rw [Nat.sub_eq_zero_of_le h]
    have : ((z - K : Nat) : Int) = z - K := by omega
    push_cast [this]; ring

def qI (C B A t : Int) : Int := C + B * t + A * (t * t)

theorem q_conv (C B A t1 t t2 : Int) (hA : 0 ≤ A) (h1 : t1 ≤ t) (h2 : t ≤ t2) :
    (t2 - t1) * qI C B A t ≤ (t2 - t) * qI C B A t1 + (t - t1) * qI C B A t2 := by
  have : (t2 - t) * qI C B A t1 + (t - t1) * qI C B A t2 - (t2 - t1) * qI C B A t =
      A * ((t - t1) * (t2 - t) * (t2 - t1)) := by simp only [qI]; ring
  have hp : 0 ≤ A * ((t - t1) * (t2 - t) * (t2 - t1)) := by
    apply mul_nonneg hA; apply mul_nonneg; apply mul_nonneg <;> linarith; linarith
  linarith

theorem q_mono_down (C B A t0 t : Int) (hA : 0 ≤ A) (hd : 2 * A * t0 + B ≤ 0) (ht : t ≤ t0) :
    qI C B A t0 ≤ qI C B A t := by
  have : qI C B A t - qI C B A t0 = (t - t0) * (B + A * (t + t0)) := by simp only [qI]; ring
  have : B + A * (t + t0) ≤ 0 := by nlinarith
  nlinarith

theorem q_mono_up (C B A t0 t : Int) (hA : 0 ≤ A) (hd : 0 ≤ 2 * A * t0 + B) (ht : t0 ≤ t) :
    qI C B A t0 ≤ qI C B A t := by
  have : qI C B A t - qI C B A t0 = (t - t0) * (B + A * (t + t0)) := by simp only [qI]; ring
  have : 0 ≤ B + A * (t + t0) := by nlinarith
  nlinarith

/-! ### rejection of out points and hole points -/

theorem keepQ_def (L : LC) (K z : Nat) :
    keepQ L (z - K) (K - z) = keepNN L (z - K) (K - z) ((z - K) + (K - z))
      (nP L.Cp L.Bp L.Bn L.Ap K z) (nP L.Cn L.Bn L.Bp L.An K z) := by
  simp only [keepQ, nP]
  congr 1
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq]; ring

theorem blt_ff {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hh : Nat.blt a b
  · rfl
  · rw [Nat.blt_eq] at hh; omega

theorem ble_ff {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hh : Nat.ble a b
  · rfl
  · rw [Nat.ble_eq] at hh; omega

theorem keepNN_out (L : LC) (wp wn aw Np Nn : Nat) (h1 : Nn ≤ Np) (h2 : L.tell ≤ L.rE * (Np - Nn)) :
    keepNN L wp wn aw Np Nn = false := by
  unfold keepNN keepM
  rw [blt_ff h1, blt_ff (show L.tell ≤ Nat.mul L.rE (Nat.sub Np Nn) from h2)]
  simp only [Bool.false_or, Bool.false_and]

theorem keepNN_hole (L : LC) (wp wn aw Np Nn : Nat) (h1 : Nn ≤ Np) (h2 : L.Dm4 * (Np - Nn) < L.tr) :
    keepNN L wp wn aw Np Nn = false := by
  unfold keepNN keepM
  rw [blt_ff h1, ble_ff (show Nat.mul L.Dm4 (Nat.sub Np Nn) < L.tr from h2)]
  simp only [Bool.false_or, Bool.false_and, Bool.and_false]

/-- integer form of the line data -/
structure QD where
  C : Int
  B : Int
  A : Int

def qd (Cp Cn Bp Bn Ap An : Nat) : QD := ⟨(Cp : Int) - Cn, (Bp : Int) - Bn, (Ap : Int) - An⟩

def tz (K z : Nat) : Int := (z : Int) - K

theorem nP_val' (Cp Cn Bp Bn Ap An K z : Nat) :
    ((nP Cp Bp Bn Ap K z : Nat) : Int) - (nP Cn Bn Bp An K z : Nat) =
      qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z) := by
  rw [nP_val]; simp only [qI, qd, tz]

theorem outP_iff (rE tell Cp Cn Bp Bn Ap An K z : Nat) :
    outP rE tell Cp Cn Bp Bn Ap An K z = true ↔
      0 ≤ qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z) ∧
      (tell : Int) ≤ rE * qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z) := by
  rw [← nP_val']
  simp only [outP, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Nat.mul_eq, Nat.sub_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    have : ((nP Cp Bp Bn Ap K z - nP Cn Bn Bp An K z : Nat) : Int) = (nP Cp Bp Bn Ap K z : Int) - nP Cn Bn Bp An K z := by omega
    rw [← this]; exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    have : ((nP Cp Bp Bn Ap K z - nP Cn Bn Bp An K z : Nat) : Int) = (nP Cp Bp Bn Ap K z : Int) - nP Cn Bn Bp An K z := by omega
    rw [← this] at h2; exact_mod_cast h2

theorem holeP_iff (tr Dm4 Cp Cn Bp Bn Ap An K z : Nat) :
    holeP tr Dm4 Cp Cn Bp Bn Ap An K z = true ↔
      0 ≤ qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z) ∧
      (Dm4 : Int) * qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z) < tr := by
  rw [← nP_val']
  simp only [holeP, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq, Nat.mul_eq, Nat.sub_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    have : ((nP Cp Bp Bn Ap K z - nP Cn Bn Bp An K z : Nat) : Int) = (nP Cp Bp Bn Ap K z : Int) - nP Cn Bn Bp An K z := by omega
    rw [← this]; exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    have : ((nP Cp Bp Bn Ap K z - nP Cn Bn Bp An K z : Nat) : Int) = (nP Cp Bp Bn Ap K z : Int) - nP Cn Bn Bp An K z := by omega
    rw [← this] at h2; exact_mod_cast h2

theorem slopeP_false (Bp Bn Ap An K z : Nat) :
    slopeP false Bp Bn Ap An K z = true ↔
      2 * (qd 0 0 Bp Bn Ap An).A * tz K z + (qd 0 0 Bp Bn Ap An).B ≤ 0 := by
  simp only [slopeP, cond_false, Nat.ble_eq, decide_eq_true_eq, qd, tz, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rcases le_total z K with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    have e : ((K - z : Nat) : Int) = K - z := by omega
    constructor
    · intro hh; have hh' : ((Bp + (2 * Ap * 0 + 2 * An * (K - z)) : Nat) : Int) ≤ ((Bn + (2 * Ap * (K - z) + 2 * An * 0) : Nat) : Int) := by exact_mod_cast hh
      push_cast [e] at hh'; nlinarith
    · intro hh; have : ((Bp + (2 * Ap * 0 + 2 * An * (K - z)) : Nat) : Int) ≤ ((Bn + (2 * Ap * (K - z) + 2 * An * 0) : Nat) : Int) := by
        push_cast [e]; nlinarith
      exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le h]
    have e : ((z - K : Nat) : Int) = z - K := by omega
    constructor
    · intro hh; have hh' : ((Bp + (2 * Ap * (z - K) + 2 * An * 0) : Nat) : Int) ≤ ((Bn + (2 * Ap * 0 + 2 * An * (z - K)) : Nat) : Int) := by exact_mod_cast hh
      push_cast [e] at hh'; nlinarith
    · intro hh; have : ((Bp + (2 * Ap * (z - K) + 2 * An * 0) : Nat) : Int) ≤ ((Bn + (2 * Ap * 0 + 2 * An * (z - K)) : Nat) : Int) := by
        push_cast [e]; nlinarith
      exact_mod_cast this

theorem slopeP_true (Bp Bn Ap An K z : Nat) :
    slopeP true Bp Bn Ap An K z = true ↔
      0 ≤ 2 * (qd 0 0 Bp Bn Ap An).A * tz K z + (qd 0 0 Bp Bn Ap An).B := by
  simp only [slopeP, cond_true, Nat.ble_eq, decide_eq_true_eq, qd, tz, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rcases le_total z K with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    have e : ((K - z : Nat) : Int) = K - z := by omega
    constructor
    · intro hh; have hh' : ((Bn + (2 * Ap * (K - z) + 2 * An * 0) : Nat) : Int) ≤ ((Bp + (2 * Ap * 0 + 2 * An * (K - z)) : Nat) : Int) := by exact_mod_cast hh
      push_cast [e] at hh'; nlinarith
    · intro hh; have : ((Bn + (2 * Ap * (K - z) + 2 * An * 0) : Nat) : Int) ≤ ((Bp + (2 * Ap * 0 + 2 * An * (K - z)) : Nat) : Int) := by
        push_cast [e]; nlinarith
      exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le h]
    have e : ((z - K : Nat) : Int) = z - K := by omega
    constructor
    · intro hh; have hh' : ((Bn + (2 * Ap * 0 + 2 * An * (z - K)) : Nat) : Int) ≤ ((Bp + (2 * Ap * (z - K) + 2 * An * 0) : Nat) : Int) := by exact_mod_cast hh
      push_cast [e] at hh'; nlinarith
    · intro hh; have : ((Bn + (2 * Ap * 0 + 2 * An * (z - K)) : Nat) : Int) ≤ ((Bp + (2 * Ap * (z - K) + 2 * An * 0) : Nat) : Int) := by
        push_cast [e]; nlinarith
      exact_mod_cast this

/-- positivity of the line quadratic from the discriminant test of the hole -/
theorem pos_of_disc (Cp Cn Bp Bn Ap An K : Nat) (h : (mkSh Cp Cn Bp Bn Ap An K).b2 < (mkSh Cp Cn Bp Bn Ap An K).c4)
    (t : Int) : 0 < qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A t := by
  simp only [mkSh, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq, Nat.pow_two] at h
  set a := Ap - An with ha
  set m := Bn + 2 * a * K with hm'
  set c' := Cp + Bn * K + a * (K * K) - (Cn + Bp * K) with hc
  have hb : 0 ≤ (m - Bp + (Bp - m)) * (m - Bp + (Bp - m)) := Nat.zero_le _
  have hpos : 0 < 4 * a * c' := by omega
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro h0; simp [h0] at hpos)
  have hc0 : 0 < c' := Nat.pos_of_ne_zero (by rintro h0; simp [h0] at hpos)
  have eA : ((Ap : Int) - An) = (a : Int) := by omega
  have eC : (c' : Int) = (Cp : Int) + Bn * K + a * (K * K) - (Cn + Bp * K) := by
    have : Cn + Bp * K ≤ Cp + Bn * K + a * (K * K) := by omega
    rw [hc]; push_cast [Nat.cast_sub this]; ring
  have eB : (((m - Bp + (Bp - m)) : Nat) : Int) * ((m - Bp + (Bp - m) : Nat) : Int) =
      ((Bp : Int) - Bn - 2 * a * K) * ((Bp : Int) - Bn - 2 * a * K) := by
    rcases le_total m Bp with hm | hm
    · rw [Nat.sub_eq_zero_of_le hm, Nat.zero_add]; push_cast [Nat.cast_sub hm]; rw [hm']; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le hm, Nat.add_zero]; push_cast [Nat.cast_sub hm]; rw [hm']; push_cast; ring
  have hD : ((Bp : Int) - Bn - 2 * a * K) * ((Bp : Int) - Bn - 2 * a * K) < 4 * a * c' := by
    rw [← eB]; exact_mod_cast h
  simp only [qI, qd]
  rw [eA]
  -- 4a q(t) = (2a z' + B')² + (4ac' - B'²), z' = t + K
  have key : 4 * (a : Int) * ((Cp : Int) - Cn + ((Bp : Int) - Bn) * t + a * (t * t)) =
      (2 * a * (t + K) + ((Bp : Int) - Bn - 2 * a * K)) * (2 * a * (t + K) + ((Bp : Int) - Bn - 2 * a * K)) +
      (4 * a * c' - ((Bp : Int) - Bn - 2 * a * K) * ((Bp : Int) - Bn - 2 * a * K)) := by
    rw [eC]; ring
  have ha' : (0 : Int) < a := by exact_mod_cast ha0
  have : 0 < 4 * (a : Int) * ((Cp : Int) - Cn + ((Bp : Int) - Bn) * t + a * (t * t)) := by
    rw [key]; nlinarith [mul_self_nonneg (2 * (a : Int) * (t + K) + ((Bp : Int) - Bn - 2 * a * K))]
  by_contra hn
  push_neg at hn
  nlinarith

/-! ### the cut points -/

theorem maxN_eq (a b : Nat) : maxN a b = max a b := by simp only [maxN, Nat.add_eq, Nat.sub_eq]; omega

theorem clamp_lo (x lo hi : Nat) : lo ≤ clampN x lo hi := by
  simp only [clampN, maxN_eq, minN_eq]; omega

theorem clamp_hi (x lo hi : Nat) : clampN x lo hi ≤ max lo hi := by
  simp only [clampN, maxN_eq, minN_eq, Nat.min_def]; split <;> omega

theorem holeSel_spec (F : NF) (Cp Cn Bp Bn Ap An K : Nat) (S : Sh) (Dm4 lo hi : Nat) (hole : Bool) (hl hh : Nat)
    (h1 : lo ≤ hl) (h2 : hh ≤ max lo hi) :
    let c := holeSel F Cp Cn Bp Bn Ap An K S Dm4 lo hi hole hl hh
    c.1 = lo ∧ c.2.2.2 = hi ∧ ((c.2.1 = hi ∧ c.2.2.1 = hi) ∨
      (lo ≤ c.2.1 ∧ c.2.1 < c.2.2.1 ∧ c.2.2.1 ≤ hi ∧ S.b2 < S.c4 ∧
        holeP F.tr Dm4 Cp Cn Bp Bn Ap An K c.2.1 = true ∧ holeP F.tr Dm4 Cp Cn Bp Bn Ap An K (c.2.2.1 - 1) = true)) := by
  intro c
  simp only [c, holeSel]
  cases hc : (hole && Nat.blt S.b2 S.c4 && Nat.blt hl hh && holeP F.tr Dm4 Cp Cn Bp Bn Ap An K hl &&
      holeP F.tr Dm4 Cp Cn Bp Bn Ap An K (Nat.sub hh 1))
  · simp
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨-, hb⟩, hlt⟩, hp1⟩, hp2⟩ := hc
    simp only [cond_true, true_and]
    refine Or.inr ⟨h1, hlt, ?_, hb, hp1, hp2⟩
    omega

theorem cutHole_spec (F : NF) (Cp Cn Bp Bn Ap An K : Nat) (S : Sh) (Dm4 lo hi : Nat) :
    let c := cutHole F Cp Cn Bp Bn Ap An K S Dm4 lo hi
    c.1 = lo ∧ c.2.2.2 = hi ∧ ((c.2.1 = hi ∧ c.2.2.1 = hi) ∨
      (lo ≤ c.2.1 ∧ c.2.1 < c.2.2.1 ∧ c.2.2.1 ≤ hi ∧ S.b2 < S.c4 ∧
        holeP F.tr Dm4 Cp Cn Bp Bn Ap An K c.2.1 = true ∧ holeP F.tr Dm4 Cp Cn Bp Bn Ap An K (c.2.2.1 - 1) = true)) :=
  holeSel_spec F Cp Cn Bp Bn Ap An K S Dm4 lo hi _ _ _ (clamp_lo _ _ _) (clamp_hi _ _ _)

theorem cutLo_spec (F : NF) (Cp Cn Bp Bn Ap An K a0 lo0 nz : Nat) (h0 : a0 ≤ lo0) (h1 : lo0 ≤ nz) :
    let lo := cutLo F Cp Cn Bp Bn Ap An K a0 lo0
    a0 ≤ lo ∧ lo ≤ nz ∧ (lo = a0 ∨ (An ≤ Ap ∧ outP F.rE F.tell Cp Cn Bp Bn Ap An K (lo - 1) = true ∧
      slopeP false Bp Bn Ap An K (lo - 1) = true)) := by
  intro lo
  simp only [lo, cutLo]
  cases hc : (Nat.beq lo0 a0 || (Nat.ble An Ap && outP F.rE F.tell Cp Cn Bp Bn Ap An K (Nat.sub lo0 1) &&
      slopeP false Bp Bn Ap An K (Nat.sub lo0 1)))
  · simp only [cond_false]; exact ⟨le_refl _, by omega, Or.inl trivial⟩
  · simp only [cond_true]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
    refine ⟨h0, h1, ?_⟩
    rcases hc with h | ⟨⟨ha, ho⟩, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨ha, ho, hs⟩

theorem cutHi_spec (F : NF) (Cp Cn Bp Bn Ap An K a0 hi0 nz : Nat) (h0 : a0 ≤ hi0) (h1 : hi0 ≤ nz) :
    let hi := cutHi F Cp Cn Bp Bn Ap An K nz hi0
    a0 ≤ hi ∧ hi ≤ nz ∧ (hi = nz ∨ (An ≤ Ap ∧ outP F.rE F.tell Cp Cn Bp Bn Ap An K hi = true ∧
      slopeP true Bp Bn Ap An K hi = true)) := by
  intro hi
  simp only [hi, cutHi]
  cases hc : (Nat.beq hi0 nz || (Nat.ble An Ap && outP F.rE F.tell Cp Cn Bp Bn Ap An K hi0 &&
      slopeP true Bp Bn Ap An K hi0))
  · simp only [cond_false]; exact ⟨by omega, le_refl _, Or.inl trivial⟩
  · simp only [cond_true]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
    refine ⟨h0, h1, ?_⟩
    rcases hc with h | ⟨⟨ha, ho⟩, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨ha, ho, hs⟩

/-! ### rejection along the line -/

section line
variable (F : NF) (p : List (Nat × Nat)) (Cp Cn Bp Bn Ap An K : Nat)

/-- the per-point test of the fast path on the line -/
def gL (w : Nat × Nat) : Bool := keepQ (mkL F p Cp Cn Bp Bn Ap An) w.1 w.2

theorem rej_out (z : Nat) (h : outP F.rE F.tell Cp Cn Bp Bn Ap An K z = true) :
    gL F p Cp Cn Bp Bn Ap An (pt K z) = false := by
  simp only [gL, pt]
  rw [keepQ_def]
  simp only [outP, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq] at h
  exact keepNN_out _ _ _ _ _ _ h.1 h.2

theorem rej_hole (z : Nat) (h0 : 0 ≤ qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z))
    (h1 : ((4 * F.Dm : Nat) : Int) * qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z) < F.tr) :
    gL F p Cp Cn Bp Bn Ap An (pt K z) = false := by
  have hh : holeP F.tr (4 * F.Dm) Cp Cn Bp Bn Ap An K z = true := (holeP_iff _ _ _ _ _ _ _ _ _ _).2 ⟨h0, h1⟩
  simp only [gL, pt]
  rw [keepQ_def]
  simp only [holeP, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.mul_eq, Nat.sub_eq] at hh
  exact keepNN_hole _ _ _ _ _ _ hh.1 hh.2

theorem rej_left (z0 z : Nat) (hA : An ≤ Ap) (ho : outP F.rE F.tell Cp Cn Bp Bn Ap An K z0 = true)
    (hs : slopeP false Bp Bn Ap An K z0 = true) (hz : z ≤ z0) : gL F p Cp Cn Bp Bn Ap An (pt K z) = false := by
  apply rej_out
  rw [outP_iff] at ho ⊢
  rw [slopeP_false] at hs
  have hA' : (0 : Int) ≤ (qd Cp Cn Bp Bn Ap An).A := by simp only [qd]; omega
  have hm := q_mono_down (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z0) (tz K z)
    hA' hs (by simp only [tz]; omega)
  have hr : (0 : Int) ≤ F.rE := by positivity
  exact ⟨by linarith [ho.1], by nlinarith [ho.2]⟩

theorem rej_right (z0 z : Nat) (hA : An ≤ Ap) (ho : outP F.rE F.tell Cp Cn Bp Bn Ap An K z0 = true)
    (hs : slopeP true Bp Bn Ap An K z0 = true) (hz : z0 ≤ z) : gL F p Cp Cn Bp Bn Ap An (pt K z) = false := by
  apply rej_out
  rw [outP_iff] at ho ⊢
  rw [slopeP_true] at hs
  have hA' : (0 : Int) ≤ (qd Cp Cn Bp Bn Ap An).A := by simp only [qd]; omega
  have hm := q_mono_up (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z0) (tz K z)
    hA' hs (by simp only [tz]; omega)
  have hr : (0 : Int) ≤ F.rE := by positivity
  exact ⟨by linarith [ho.1], by nlinarith [ho.2]⟩

theorem rej_mid (z1 z2 z : Nat) (hpos : (mkSh Cp Cn Bp Bn Ap An K).b2 < (mkSh Cp Cn Bp Bn Ap An K).c4)
    (h1 : holeP F.tr (4 * F.Dm) Cp Cn Bp Bn Ap An K z1 = true) (h2 : holeP F.tr (4 * F.Dm) Cp Cn Bp Bn Ap An K z2 = true)
    (hz1 : z1 ≤ z) (hz2 : z ≤ z2) : gL F p Cp Cn Bp Bn Ap An (pt K z) = false := by
  rw [holeP_iff] at h1 h2
  set q := qI (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A
  have hq : ∀ t, 0 < q t := pos_of_disc Cp Cn Bp Bn Ap An K hpos
  have hA : (0 : Int) ≤ (qd Cp Cn Bp Bn Ap An).A := by
    simp only [mkSh, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq] at hpos
    have : 0 < Ap - An := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hpos)
    simp only [qd]; omega
  apply rej_hole F p Cp Cn Bp Bn Ap An K z (le_of_lt (hq _))
  set D : Int := ((4 * F.Dm : Nat) : Int)
  have hD : 0 ≤ D := by positivity
  have hc := q_conv (qd Cp Cn Bp Bn Ap An).C (qd Cp Cn Bp Bn Ap An).B (qd Cp Cn Bp Bn Ap An).A (tz K z1) (tz K z) (tz K z2) hA
    (by simp only [tz]; omega) (by simp only [tz]; omega)
  have e1 : tz K z2 - tz K z1 = (z2 : Int) - z1 := by simp only [tz]; ring
  have a1 : 0 ≤ tz K z2 - tz K z := by simp only [tz]; omega
  have a2 : 0 ≤ tz K z - tz K z1 := by simp only [tz]; omega
  rcases Nat.eq_or_lt_of_le (Nat.le_trans hz1 hz2) with he | hlt
  · have : z = z1 := by omega
    subst this; exact h1.2
  · have hd : 0 < tz K z2 - tz K z1 := by simp only [tz]; omega
    have m1 : (tz K z2 - tz K z) * (D * q (tz K z1)) ≤ (tz K z2 - tz K z) * (F.tr - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [h1.2]) a1
    have m2 : (tz K z - tz K z1) * (D * q (tz K z2)) ≤ (tz K z - tz K z1) * (F.tr - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [h2.2]) a2
    have m3 : (tz K z2 - tz K z1) * (D * q (tz K z)) ≤
        (tz K z2 - tz K z) * (D * q (tz K z1)) + (tz K z - tz K z1) * (D * q (tz K z2)) := by
      have := mul_le_mul_of_nonneg_left hc hD; nlinarith
    have m4 : (tz K z2 - tz K z1) * (D * q (tz K z)) ≤ (tz K z2 - tz K z1) * (F.tr - 1) := by nlinarith
    have := le_of_mul_le_mul_left m4 hd
    linarith

end line

/-! ### the filter on the cut line -/

theorem filter_cut (g : Nat × Nat → Bool) (K a0 nz lo hi hl hh : Nat)
    (hlo : a0 ≤ lo ∧ lo ≤ nz) (hhi : a0 ≤ hi ∧ hi ≤ nz)
    (rL : ∀ z, a0 ≤ z → z < lo → g (pt K z) = false) (rH : ∀ z, hi ≤ z → z < nz → g (pt K z) = false)
    (hole : (hl = hi ∧ hh = hi) ∨ (lo ≤ hl ∧ hl < hh ∧ hh ≤ hi ∧ ∀ z, hl ≤ z → z < hh → g (pt K z) = false)) :
    (wsOf K a0 nz).filter g = (wsOf K lo hl ++ wsOf K hh hi).filter g := by
  have nilL : ∀ a b, (∀ z, a ≤ z → z < b → g (pt K z) = false) → (wsOf K a b).filter g = [] := by
    intro a b h
    apply filter_nil_of
    intro w hw
    obtain ⟨z, h1, h2, rfl⟩ := mem_wsOf.1 hw
    exact h z h1 h2
  rcases hole with ⟨e1, e2⟩ | ⟨h1, h2, h3, hm⟩
  · rw [e1, e2]
    have e0 : wsOf K hi hi = [] := by simp [wsOf_eq]
    rw [e0, List.append_nil]
    by_cases hle : lo ≤ hi
    · rw [wsOf_split K a0 lo nz hlo.1 (by omega), wsOf_split K lo hi nz hle hhi.2, List.filter_append,
        List.filter_append, nilL a0 lo rL, nilL hi nz rH]
      simp
    · have e1 : wsOf K lo hi = [] := by simp [wsOf_eq]; omega
      rw [e1, nilL a0 nz (fun z h1 h2 => if hz : z < lo then rL z h1 hz else rH z (by omega) h2)]
      rfl
  · rw [wsOf_split K a0 lo nz hlo.1 (by omega), wsOf_split K lo hl nz h1 (by omega),
      wsOf_split K hl hh nz (by omega) (by omega), wsOf_split K hh hi nz h3 hhi.2]
    simp only [List.filter_append, nilL a0 lo rL, nilL hl hh hm, nilL hi nz rH, List.nil_append, List.append_nil]

/-! ### main equalities -/

theorem lineSurvF_eq (F : NF) (p : List (Nat × Nat)) (K a0 : Nat) (ha : a0 ≤ 2 * K + 1) :
    lineSurvF F p K a0 = lineSurv F p (wsOf K a0 (2 * K + 1)) := by
  rw [lineSurv_mkL]
  unfold lineSurvF
  rw [lineQ_eta]
  set Cp := (lq p.length p F.adjT).1
  set Cn := (lq p.length p F.adjT).2.1
  set Bp := (lq p.length p F.adjT).2.2.1
  set Bn := (lq p.length p F.adjT).2.2.2.1
  set Ap := (lq p.length p F.adjT).2.2.2.2.1
  set An := (lq p.length p F.adjT).2.2.2.2.2
  have hk : (fun w : Nat × Nat => keepL (mkL F p Cp Cn Bp Bn Ap An) w) = gL F p Cp Cn Bp Bn Ap An := by
    funext w; simp only [gL, keepQ_eq]
  rw [hk]
  show lineSurv.lineOut p ((wsOf K _ _ ++ wsOf K _ _).filter (gL F p Cp Cn Bp Bn Ap An)) = _
  congr 1
  -- the cut points
  set S := mkSh Cp Cn Bp Bn Ap An K
  set nz := Nat.add (Nat.mul 2 K) 1
  have hnz : nz = 2 * K + 1 := rfl
  set lo0 := outerLo S (Nat.div (Nat.sub F.tell 1) F.rE) a0 nz
  set hi0 := outerHi S (Nat.div (Nat.sub F.tell 1) F.rE) a0 nz
  have hmx : max a0 nz ≤ nz := by omega
  have b0 : a0 ≤ lo0 ∧ lo0 ≤ nz := ⟨clamp_lo _ _ _, le_trans (clamp_hi _ _ _) hmx⟩
  have b1 : a0 ≤ hi0 ∧ hi0 ≤ nz := ⟨clamp_lo _ _ _, le_trans (clamp_hi _ _ _) hmx⟩
  obtain ⟨l1, l2, l3⟩ := cutLo_spec F Cp Cn Bp Bn Ap An K a0 lo0 nz b0.1 b0.2
  obtain ⟨u1, u2, u3⟩ := cutHi_spec F Cp Cn Bp Bn Ap An K a0 hi0 nz b1.1 b1.2
  set lo := cutLo F Cp Cn Bp Bn Ap An K a0 lo0
  set hi := cutHi F Cp Cn Bp Bn Ap An K nz hi0
  obtain ⟨c1, c2, c3⟩ := cutHole_spec F Cp Cn Bp Bn Ap An K S (Nat.mul 4 F.Dm) lo hi
  have hc : cuts F Cp Cn Bp Bn Ap An K a0 nz = cutHole F Cp Cn Bp Bn Ap An K S (Nat.mul 4 F.Dm) lo hi := rfl
  rw [hc, ← hnz]
  set c := cutHole F Cp Cn Bp Bn Ap An K S (Nat.mul 4 F.Dm) lo hi
  rw [c1, c2] at *
  symm
  apply filter_cut _ K a0 nz lo hi c.2.1 c.2.2.1 ⟨l1, l2⟩ ⟨u1, u2⟩
  · intro z hz1 hz2
    rcases l3 with h | ⟨hA, ho, hs⟩
    · omega
    · exact rej_left F p Cp Cn Bp Bn Ap An K (lo - 1) z hA ho hs (by omega)
  · intro z hz1 _
    rcases u3 with h | ⟨hA, ho, hs⟩
    · omega
    · exact rej_right F p Cp Cn Bp Bn Ap An K hi z hA ho hs hz1
  · rcases c3 with h | ⟨h1, h2, h3, hb, hp1, hp2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, h3, fun z hz1 hz2 => ?_⟩
      exact rej_mid F p Cp Cn Bp Bn Ap An K c.2.1 (c.2.2.1 - 1) z hb hp1 hp2 hz1 (by omega)

theorem lineSurvF_zero (F : NF) (p : List (Nat × Nat)) (K : Nat) :
    lineSurvF F p K 0 = lineSurv F p (rangeZP K) := by
  rw [lineSurvF_eq F p K 0 (by omega), rangeZP_wsOf]

theorem lineSurvF_pos (F : NF) (p : List (Nat × Nat)) (K : Nat) :
    lineSurvF F p K (K + 1) = lineSurv F p (rangePP K) := by
  rw [lineSurvF_eq F p K (K + 1) (by omega), rangePP_wsOf]

/-! ### the fast whole-rep check is the checker -/

theorem surv3F_eq (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (B : List Nat) :
    surv3F F B = surv3 b J F B := by
  simp only [surv3F, surv3, lineSurvF_zero, lineSurvF_pos]

theorem node3SurvOKF_eq (P : Node3) : node3SurvOKF P = node3SurvOK P := by
  simp only [node3SurvOKF, node3SurvOK, surv3F_eq P.b P.J]

theorem survSliceF_eq (R : Rep6) (x : Nat × Nat) : survSliceF R x = survSlice R x := by
  simp only [survSliceF, survSlice, lineSurvF_zero, lineSurvF_pos]

theorem xyOKF_eq : xyOKF = xyOK := by
  funext R cs x y; simp only [xyOKF, xyOK, survXYF, survXY, lineSurvF_zero]

theorem x0y0OKF_eq : x0y0OKF = x0y0OK := by
  funext R cs; simp only [x0y0OKF, x0y0OK, survX0Y0F, survX0Y0, lineSurvF_zero, lineSurvF_pos]

theorem child6TopOKF_eq : child6TopOKF = child6TopOK := by
  funext R ch; rcases ch with ⟨c, k⟩; cases k <;> simp only [child6TopOKF, child6TopOK, node3SurvOKF_eq, forceI_eq]

theorem child6OKF_eq : child6OKF = child6OK := by
  funext R ch; rcases ch with ⟨c, k⟩; cases k <;> simp only [child6OKF, child6OK, node3OKF, node3OK, node3SurvOKF_eq, forceI_eq]

theorem sliceOKF_eq : sliceOKF = sliceOK := by
  funext R cs x; simp only [sliceOKF, sliceOK, survSliceF_eq]

theorem chunkTopOKF_eq : chunkTopOKF = chunkTopOK := by
  funext R cs a kids; simp only [chunkTopOKF, chunkTopOK, child6TopOKF_eq]

theorem chunkOKF_eq : chunkOKF = chunkOK := by
  funext R cs a kids; simp only [chunkOKF, chunkOK, child6OKF_eq]

theorem checkRep6F_eq : checkRep6F = checkRep6 := by
  funext R cs kids; simp only [checkRep6F, checkRep6, sliceOKF_eq, chunkOKF_eq]

end Gen6.FastC
