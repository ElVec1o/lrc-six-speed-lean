import LRSpectrumFull.Sext6.Gen6.Check6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Lane B, n = 6, step 1: leaf-level soundness of `Check6` (2026-12-10)

Port of `Gen5/Lemmas.lean` and the leaf part of `Gen5/Sound.lean` to `Check6` (same leaf code, `n = 6`).
Main result `leafOK_sound6`.
-/

namespace Gen6

/-! ## 1. fast path -/

theorem toI_eq (a b : Nat) : toI (a, b) = (a : Int) - b := by
  simp [toI, Int.subNatNat_eq_coe]

theorem term_eq (ap an up un vp vn : Nat) :
    term ap an up un vp vn (fun tp tn => ((tp : Int) - tn)) =
      ((ap : Int) - an) * ((up : Int) - un) * ((vp : Int) - vn) := by
  simp only [term, force_eq, Nat.add_eq, Nat.mul_eq]
  push_cast; ring

theorem distP_eq (p n M : Nat) (hM : 0 < M) :
    (distP p n M : Int) = dist ((p : Int) - n) M := by
  simp only [distP, force_eq, dist]
  have hMi : (0 : Int) < M := by exact_mod_cast hM
  have key : (((p + n * (M - 1)) % M : Nat) : Int) = ((p : Int) - n) % M := by
    rw [Int.natCast_mod]
    have : ((p + n * (M - 1) : Nat) : Int) = ((p : Int) - n) + n * M := by
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM))]
      ring
    rw [this, Int.add_mul_emod_self_right]
  have hlt : (p + n * (M - 1)) % M < M := Nat.mod_lt _ hM
  show ((min ((p + n * (M - 1)) % M) (M - (p + n * (M - 1)) % M) : Nat) : Int) = _
  rw [Nat.cast_min, Nat.cast_sub hlt.le, key]

/-! ## 2. time witness -/

/-- `nearestIntDist x = min (fract x) (1 - fract x)`; at `x = m/q` this is `dist m q / q`. -/
theorem witness_dist (m q : Int) (hq : 0 < q) :
    min (Int.fract ((m : ℝ) / q)) (1 - Int.fract ((m : ℝ) / q)) = (dist m q : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : Int.fract ((m : ℝ) / q) = ((m % q : Int) : ℝ) / q := by
    rw [Int.fract_eq_iff]
    have h0 : 0 ≤ m % q := Int.emod_nonneg _ hq.ne'
    have h1 : m % q < q := Int.emod_lt_of_pos _ hq
    refine ⟨div_nonneg (by exact_mod_cast h0) hqr.le, (div_lt_one hqr).2 (by exact_mod_cast h1), m / q, ?_⟩
    have e := Int.ediv_add_emod m q
    field_simp
    have e' : ((m : Int) : ℝ) = (q : ℝ) * ((m / q : Int) : ℝ) + ((m % q : Int) : ℝ) := by
      exact_mod_cast e.symm
    rw [e']; ring
  rw [hf, dist]
  have e1 : (1 : ℝ) - ((m % q : Int) : ℝ) / q = ((q - m % q : Int) : ℝ) / q := by
    push_cast; field_simp
  rw [e1, min_div_div_right hqr.le]
  push_cast; rfl

theorem witness_ok (v a q : Int) (hq : 0 < q) (h : q ≤ 6 * dist (v * a) q) :
    (1 : ℝ) / 6 ≤ min (Int.fract ((v : ℝ) * ((a : ℝ) / q))) (1 - Int.fract ((v : ℝ) * ((a : ℝ) / q))) := by
  have e : (v : ℝ) * ((a : ℝ) / q) = ((v * a : Int) : ℝ) / q := by push_cast; ring
  rw [e, witness_dist _ _ hq]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hqr]
  have : (q : ℝ) ≤ 6 * (dist (v * a) q : ℝ) := by exact_mod_cast h
  linarith

/-! ## 3. polygon (linear part) -/

/-- If an integer `z·q` lies between the values of `c` at two points `P, P'`, some point of the segment
has value exactly `z·q`; affine constraints satisfied at both ends hold there too. -/
theorem polygon_segment (c1 c2 : ℝ) (P P' : ℝ × ℝ) (z : ℝ)
    (hlo : c1 * P.1 + c2 * P.2 ≤ z) (hhi : z ≤ c1 * P'.1 + c2 * P'.2) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      c1 * (P.1 + s * (P'.1 - P.1)) + c2 * (P.2 + s * (P'.2 - P.2)) = z := by
  set f0 := c1 * P.1 + c2 * P.2
  set f1 := c1 * P'.1 + c2 * P'.2
  rcases eq_or_lt_of_le (le_trans hlo hhi) with h | h
  · exact ⟨0, le_refl _, zero_le_one, by simp; linarith⟩
  · refine ⟨(z - f0) / (f1 - f0), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), ?_⟩
    have hne : f1 - f0 ≠ 0 := by linarith
    field_simp
    ring_nf
    nlinarith [hne]

theorem constraint_segment (a1 a2 lo hi : ℝ) (P P' : ℝ × ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : lo ≤ a1 * P.1 + a2 * P.2 ∧ a1 * P.1 + a2 * P.2 ≤ hi)
    (h1 : lo ≤ a1 * P'.1 + a2 * P'.2 ∧ a1 * P'.1 + a2 * P'.2 ≤ hi) :
    lo ≤ a1 * (P.1 + s * (P'.1 - P.1)) + a2 * (P.2 + s * (P'.2 - P.2)) ∧
      a1 * (P.1 + s * (P'.1 - P.1)) + a2 * (P.2 + s * (P'.2 - P.2)) ≤ hi := by
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, mul_nonneg hs0 (sub_nonneg.2 hs1)]

/-! ## 4. box covers ellipsoid -/

/-- Cauchy–Schwarz in integer form for a Gram matrix `Γ = B Bᵀ` (rows `b_i` of an integer basis):
`c_i = ⟨g, b_i⟩` with `g = π(h)`, `|g|² = N/D`, so `c_i² ≤ |g|² |b_i|²`. Stated via the projection vector. -/
theorem box_cover {n : Nat} (g b : Fin n → ℝ) (ci : ℝ) (hci : ci = ∑ x, g x * b x) :
    ci ^ 2 ≤ (∑ x, g x ^ 2) * (∑ x, b x ^ 2) := by
  subst hci
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g b



theorem mem_rangeZP {B : Nat} {x : Nat × Nat} (hx : x.1 ≤ B ∧ x.2 ≤ B ∧ (x.1 = 0 ∨ x.2 = 0)) :
    x ∈ rangeZP B := by
  obtain ⟨a, b⟩ := x
  simp only [rangeZP, List.mem_map, List.mem_range, Prod.mk.injEq]
  obtain ⟨ha, hb, h0⟩ := hx
  rcases h0 with h0 | h0
  · subst h0
    exact ⟨B - b, by omega, by omega, by omega⟩
  · subst h0
    exact ⟨B + a, by omega, by omega, by omega⟩

theorem mem_rangePP {B : Nat} {a : Nat} (h1 : 1 ≤ a) (h2 : a ≤ B) : (a, 0) ∈ rangePP B := by
  simp only [rangePP, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨a - 1, by omega, by omega, trivial⟩

/-- the box of a rep, as pairs: `|x| ≤ B₀` etc., each pair with one zero part -/
def InBoxP (B : Nat) (x : Nat × Nat) : Prop := x.1 ≤ B ∧ x.2 ≤ B ∧ (x.1 = 0 ∨ x.2 = 0)

/-- Enumeration completeness at a rep: a normalised class of the box (here: `x > 0`) that passes `keep3F`
is in `survRep`. -/
theorem toI_pn (x : Int) : toI (pos x, neg x) = x := by
  simp only [toI, pos, neg, Int.subNatNat_eq_coe]; omega

theorem pn_inBox {B : Nat} {x : Int} (h : x.natAbs ≤ B) : InBoxP B (pos x, neg x) := by
  simp only [InBoxP, pos, neg]
  have h1 := Int.toNat_eq_max x
  have h2 := Int.toNat_eq_max (-x)
  omega

theorem pn_pos {B : Nat} {x : Int} (h0 : 0 < x) (h : x.natAbs ≤ B) :
    (pos x, neg x) = (x.toNat, 0) ∧ 1 ≤ x.toNat ∧ x.toNat ≤ B := by
  simp only [pos, neg]
  have h1 := Int.toNat_eq_max x
  have h2 := Int.toNat_eq_max (-x)
  refine ⟨Prod.ext rfl (by omega), by omega, by omega⟩

theorem toI_nat0 (x : Int) (h : 0 < x) : toI (x.toNat, 0) = x := by
  simp only [toI, Int.subNatNat_eq_coe]
  have h1 := Int.toNat_eq_max x
  omega

/-! ## fast path = integer inequalities (rep level) -/

def tp (ap an up un vp vn : Nat) : Nat := (ap * up + an * un) * vp + (ap * un + an * up) * vn
def tn (ap an up un vp vn : Nat) : Nat := (ap * up + an * un) * vn + (ap * un + an * up) * vp

theorem term_def {α : Sort _} (ap an up un vp vn : Nat) (k : Nat → Nat → α) :
    term ap an up un vp vn k = k (tp ap an up un vp vn) (tn ap an up un vp vn) := by
  simp only [term, force_eq, tp, tn, Nat.add_eq, Nat.mul_eq]

theorem tp_tn (ap an up un vp vn : Nat) :
    ((tp ap an up un vp vn : Nat) : Int) - (tn ap an up un vp vn : Nat) =
      ((ap : Int) - an) * ((up : Int) - un) * ((vp : Int) - vn) := by
  simp only [tp, tn]; push_cast; ring

theorem pn_sub (x : Int) : ((pos x : Nat) : Int) - (neg x : Nat) = x := by
  simp only [pos, neg]
  have := Int.toNat_eq_max x; have := Int.toNat_eq_max (-x); omega

theorem pn_add (x : Int) : pos x + neg x = x.natAbs := by
  simp only [pos, neg]
  have := Int.toNat_eq_max x; have := Int.toNat_eq_max (-x); omega

/-- the quadratic form `cᵀ adj c` written with the six upper entries of `adj` -/
theorem pos_cast (x : Int) : ((pos x : Nat) : Int) = (neg x : Nat) + x := by
  have := pn_sub x; omega

theorem tp_cast (ap an up un vp vn : Nat) :
    ((tp ap an up un vp vn : Nat) : Int) = (tn ap an up un vp vn : Nat) +
      ((ap : Int) - an) * ((up : Int) - un) * ((vp : Int) - vn) := by
  have := tp_tn ap an up un vp vn; omega

theorem toNat_mul_lt {a b N : Int} {n : Nat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : (n : Int) = N)
    (h : a * N < b) : a.toNat * n < b.toNat := by
  have : ((a.toNat * n : Nat) : Int) < (b.toNat : Int) := by
    push_cast; rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, hn]; exact h
  exact_mod_cast this

theorem dot_self_nonneg (l : List Int) : 0 ≤ dot l l := by
  induction l with
  | nil => simp [dot]
  | cons a l ih => simp only [dot]; nlinarith [mul_self_nonneg a]

theorem getD_nonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) (i : Nat) : 0 ≤ l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simpa using h a (by simp)
    | succ i => simpa using ih (fun x hx => h x (by simp [hx])) i

def polyKill (q : Int) (poly : List (Int × Int)) (c1 c2 : Int) : Bool :=
  match poly.map (fun p => c1 * p.1 + c2 * p.2) with
  | [] => false
  | x :: xs =>
    let lo := xs.foldl min x
    let hi := xs.foldl max x
    decide (q * (-((-lo) / q)) ≤ hi)

/-! ## polygon fast path = integer polygon test -/

def wv (off c1p c1n c2p c2n : Nat) (v : Nat × Nat × Nat × Nat) : Nat × Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.mul c1p v.1) (Nat.mul c1n v.2.1)) (Nat.add (Nat.mul c2p v.2.2.1) (Nat.mul c2n v.2.2.2))) off,
   Nat.add (Nat.add (Nat.mul c1p v.2.1) (Nat.mul c1n v.1)) (Nat.add (Nat.mul c2p v.2.2.2) (Nat.mul c2n v.2.2.1)))

def polyKeepG {α : Type} (q : Nat) (w : α → Nat × Nat) (vs : List α) : Bool :=
  match vs with
  | [] => true
  | v0 :: rest =>
    let p0 := w v0
    Nat.blt p0.1 p0.2 ||
    (force (Nat.sub p0.1 p0.2) fun w0 => force (Nat.div w0 q) fun k0 =>
      (rest.any fun v => let p := w v; Nat.blt p.1 p.2) ||
      (Nat.beq (Nat.mod w0 q) 0 == false &&
       rest.all fun v => let p := w v; force (Nat.sub p.1 p.2) fun wv =>
         Nat.beq (Nat.div wv q) k0 && !(Nat.beq (Nat.mod wv q) 0)))

theorem polyKeepF_eq (q off c1p c1n c2p c2n : Nat) (vs : List (Nat × Nat × Nat × Nat)) :
    polyKeepF q off c1p c1n c2p c2n vs = polyKeepG q (wv off c1p c1n c2p c2n) vs := by
  cases vs <;> rfl

theorem strip (q K v : Int) (hq : 0 < q) (h1 : q * K < v) (h2 : v < q * (K + 1)) :
    v / q = K ∧ v % q ≠ 0 := by
  have e := Int.ediv_add_emod v q
  have r0 := Int.emod_nonneg v hq.ne'
  have r1 := Int.emod_lt_of_pos v hq
  have hk : v / q = K := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : v / q + 1 ≤ K := hl
      nlinarith
    · have : K + 1 ≤ v / q := hl
      nlinarith
  refine ⟨hk, fun h0 => ?_⟩
  rw [hk, h0] at e
  linarith

theorem polyKeepG_true {α : Type} (q : Nat) (hq : 0 < q) (w : α → Nat × Nat) (vs : List α) (K : Int)
    (h : ∀ v ∈ vs, (q : Int) * K < ((w v).1 : Int) - (w v).2 ∧ ((w v).1 : Int) - (w v).2 < q * (K + 1)) :
    polyKeepG q w vs = true := by
  match vs with
  | [] => rfl
  | v0 :: rest =>
    have hqI : (0 : Int) < q := by exact_mod_cast hq
    -- every value is nonnegative? not needed: negative values take the "keep" branch
    simp only [polyKeepG, force_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true,
      List.all_eq_true]
    by_cases h0 : (w v0).1 < (w v0).2
    · exact Or.inl h0
    right
    by_cases h1 : ∃ x ∈ rest, (w x).1 < (w x).2
    · exact Or.inl h1
    right
    push_neg at h0 h1
    have key : ∀ v ∈ v0 :: rest, (w v).2 ≤ (w v).1 →
        (((Nat.sub (w v).1 (w v).2) / q : Nat) : Int) = K ∧ (Nat.sub (w v).1 (w v).2) % q ≠ 0 := by
      intro v hv hle
      obtain ⟨a, b⟩ := h v hv
      have hc : ((Nat.sub (w v).1 (w v).2 : Nat) : Int) = ((w v).1 : Int) - (w v).2 := by
        rw [Nat.sub_eq]; omega
      obtain ⟨s1, s2⟩ := strip q K _ hqI (hc ▸ a) (hc ▸ b)
      refine ⟨by rw [Int.natCast_div, ← s1], fun hm => s2 ?_⟩
      have : (((Nat.sub (w v).1 (w v).2) % q : Nat) : Int) = 0 := by rw [hm]; rfl
      rw [Int.natCast_mod] at this
      exact this
    obtain ⟨k0a, k0b⟩ := key v0 (by simp) h0
    refine ⟨?_, ?_⟩
    · simp only [beq_iff_eq]
      rw [Bool.eq_false_iff]; intro hb; exact k0b (Nat.eq_of_beq_eq_true hb)
    · intro v hv
      obtain ⟨ka, kb⟩ := key v (by simp [hv]) (h1 v hv)
      simp only [Bool.not_eq_true']
      refine ⟨?_, ?_⟩
      · have : (Nat.sub (w v).1 (w v).2) / q = (Nat.sub (w v0).1 (w v0).2) / q := by
          exact_mod_cast ka.trans k0a.symm
        rw [show Nat.div (Nat.sub (w v).1 (w v).2) q = Nat.div (Nat.sub (w v0).1 (w v0).2) q from this]; exact Nat.beq_refl _
      · rw [Bool.eq_false_iff]; intro hb; exact kb (Nat.eq_of_beq_eq_true hb)

theorem foldl_min_le (xs : List Int) (x : Int) : ∀ y ∈ x :: xs, xs.foldl min x ≤ y := by
  induction xs generalizing x with
  | nil => simp
  | cons a l ih =>
    intro y hy
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hy with h | h
    · subst h; exact le_trans (ih (min y a) (min y a) List.mem_cons_self) (min_le_left _ _)
    · rcases List.mem_cons.1 h with h' | h'
      · subst h'; exact le_trans (ih (min x y) (min x y) List.mem_cons_self) (min_le_right _ _)
      · exact ih _ _ (List.mem_cons_of_mem _ h')

theorem le_foldl_max (xs : List Int) (x : Int) : ∀ y ∈ x :: xs, y ≤ xs.foldl max x := by
  induction xs generalizing x with
  | nil => simp
  | cons a l ih =>
    intro y hy
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hy with h | h
    · subst h; exact le_trans (le_max_left _ _) (ih (max y a) (max y a) List.mem_cons_self)
    · rcases List.mem_cons.1 h with h' | h'
      · subst h'; exact le_trans (le_max_right _ _) (ih (max x y) (max x y) List.mem_cons_self)
      · exact ih _ _ (List.mem_cons_of_mem _ h')

/-- If the integer polygon test does not kill the line, all values `c·p` lie strictly between two
consecutive multiples of `q`. -/
theorem polyKill_false (q : Int) (hq : 0 < q) (poly : List (Int × Int)) (c1 c2 : Int)
    (h : polyKill q poly c1 c2 = false) (hne : poly ≠ []) :
    ∃ K : Int, ∀ p ∈ poly, q * K < c1 * p.1 + c2 * p.2 ∧ c1 * p.1 + c2 * p.2 < q * (K + 1) := by
  unfold polyKill at h
  generalize hv : poly.map (fun p => c1 * p.1 + c2 * p.2) = vals at h
  match vals, hv with
  | [], hv => exact absurd (List.map_eq_nil_iff.1 hv) hne
  | x :: xs, hv =>
    simp only [decide_eq_false_iff_not, not_le] at h
    refine ⟨-((-(xs.foldl min x)) / q) - 1, fun p hp => ?_⟩
    have hm : c1 * p.1 + c2 * p.2 ∈ x :: xs := by rw [← hv]; exact List.mem_map_of_mem hp
    have l1 := foldl_min_le xs x _ hm
    have l2 := le_foldl_max xs x _ hm
    set lo := xs.foldl min x
    have e := Int.ediv_add_emod (-lo) q
    have r1 := Int.emod_lt_of_pos (-lo) hq
    constructor
    · nlinarith
    · nlinarith

/-! ## leaf level -/

def Np2 (F : LF) (c1p c1n c2p c2n : Nat) : Nat :=
  tp F.a11p F.a11n c1p c1n c1p c1n + tp F.a22p F.a22n c2p c2n c2p c2n + 2 * tp F.a12p F.a12n c1p c1n c2p c2n
def Nn2 (F : LF) (c1p c1n c2p c2n : Nat) : Nat :=
  tn F.a11p F.a11n c1p c1n c1p c1n + tn F.a22p F.a22n c2p c2n c2p c2n + 2 * tn F.a12p F.a12n c1p c1n c2p c2n
theorem Np2_def (F : LF) (c1p c1n c2p c2n : Nat) :
    tp F.a11p F.a11n c1p c1n c1p c1n + tp F.a22p F.a22n c2p c2n c2p c2n + 2 * tp F.a12p F.a12n c1p c1n c2p c2n =
    Np2 F c1p c1n c2p c2n := rfl
theorem Nn2_def (F : LF) (c1p c1n c2p c2n : Nat) :
    tn F.a11p F.a11n c1p c1n c1p c1n + tn F.a22p F.a22n c2p c2n c2p c2n + 2 * tn F.a12p F.a12n c1p c1n c2p c2n =
    Nn2 F c1p c1n c2p c2n := rfl

def adjN2 (d : LD) (c1 c2 : Int) : Int := d.a11 * c1 * c1 + d.a22 * c2 * c2 + 2 * (d.a12 * c1 * c2)

theorem N2_val (L : Leaf) (d : LD) (c1 c2 : Int) :
    ((Np2 (mkLF L d) (pos c1) (neg c1) (pos c2) (neg c2) : Nat) : Int) -
      (Nn2 (mkLF L d) (pos c1) (neg c1) (pos c2) (neg c2) : Nat) = adjN2 d c1 c2 := by
  simp only [Np2, Nn2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, tp_cast, mkLF, pn_sub, adjN2]
  ring

theorem distP_lin2 (x y a0 a1 : Int) (M : Nat) (hM : 0 < M) :
    ((distP (pos x * pos a0 + neg x * neg a0 + (pos y * pos a1 + neg y * neg a1))
      (pos x * neg a0 + neg x * pos a0 + (pos y * neg a1 + neg y * pos a1)) M : Nat) : Int) =
      dist (x * a0 + y * a1) M := by
  rw [distP_eq _ _ _ hM]
  congr 1
  push_cast
  simp only [pos_cast]
  ring

/-- integer meaning of `keep2F` -/
def keepI2 (L : Leaf) (d : LD) (c1 c2 : Int) : Prop :=
  Nat.gcd c1.natAbs c2.natAbs = 1 ∧ polyKill L.q L.poly c1 c2 = false ∧
  (adjN2 d c1 c2 < 0 ∨
   (4 * L.ball.r * L.ball.r * adjN2 d c1 c2 < d.D * P60 ∧ 3 * d.D * d.D ≤ 4 * d.Dm * adjN2 d c1 c2 ∧
    d.D * d.D ≤ adjN2 d c1 c2 * d.Dm +
      dist (c1 * d.ab.getD 0 0 + c2 * d.ab.getD 1 0) d.D * dist (c1 * d.ab.getD 0 0 + c2 * d.ab.getD 1 0) d.D ∧
    uKeep d.bp L.J [c1, c2] = true))

theorem wv_val (off : Nat) (c1 c2 : Int) (p : Int × Int) :
    (((wv off (pos c1) (neg c1) (pos c2) (neg c2) (pos p.1, neg p.1, pos p.2, neg p.2)).1 : Nat) : Int) -
      ((wv off (pos c1) (neg c1) (pos c2) (neg c2) (pos p.1, neg p.1, pos p.2, neg p.2)).2 : Nat) =
      c1 * p.1 + c2 * p.2 + off := by
  simp only [wv, Nat.add_eq, Nat.mul_eq]
  push_cast
  simp only [pos_cast]
  ring

theorem keep2F_of_keepI2 (L : Leaf) (d : LD) (c1 c2 : Int) (hD : 0 < d.D) (hDm : 0 ≤ d.Dm)
    (hq : 0 < L.q) (hpoly : L.poly ≠ []) (h : keepI2 L d c1 c2) :
    keep2F L d.bp (mkLF L d) (pos c1) (neg c1) (pos c2) (neg c2) = true := by
  obtain ⟨hg, hp, h⟩ := h
  simp only [keep2F, term_def, force_eq, Nat.add_eq, Nat.mul_eq, Bool.or_eq_true, Bool.and_eq_true,
    Nat.blt_eq, Nat.ble_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [pn_add, pn_add, hg]; rfl
  · -- polygon
    obtain ⟨K, hK⟩ := polyKill_false L.q hq L.poly c1 c2 hp hpoly
    have hqn : 0 < L.q.toNat := by omega
    have hqc : ((L.q.toNat : Nat) : Int) = L.q := Int.toNat_of_nonneg hq.le
    rw [polyKeepF_eq]
    simp only [mkLF]
    generalize hoff : (L.e1 * List.foldl (fun m p => max m p.1.natAbs) 0 L.poly +
      L.e2 * List.foldl (fun m p => max m p.2.natAbs) 0 L.poly) / L.q.toNat = j
    apply polyKeepG_true _ hqn _ _ (K + 1 + j)
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨p, hp', rfl⟩ := hv
    rw [wv_val]
    obtain ⟨a, b⟩ := hK p hp'
    push_cast
    rw [hqc]
    constructor <;> nlinarith
  · rw [Np2_def, Nn2_def]
    have hN := N2_val L d c1 c2
    generalize Np2 (mkLF L d) (pos c1) (neg c1) (pos c2) (neg c2) = Np at hN ⊢
    generalize Nn2 (mkLF L d) (pos c1) (neg c1) (pos c2) (neg c2) = Nn at hN ⊢
    by_cases hneg : adjN2 d c1 c2 < 0
    · left; omega
    rcases h with h0 | ⟨h1, h2, h4, h5⟩
    · exact absurd h0 hneg
    right
    have hn : ((Nat.sub Np Nn : Nat) : Int) = adjN2 d c1 c2 := by
      rw [Nat.sub_eq]; omega
    generalize Nat.sub Np Nn = n at hn ⊢
    have hDn : 0 < d.D.toNat := by omega
    have hDc : ((d.D.toNat : Nat) : Int) = d.D := Int.toNat_of_nonneg hD.le
    have hDmc : ((d.Dm.toNat : Nat) : Int) = d.Dm := Int.toNat_of_nonneg hDm
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [mkLF]
      exact toNat_mul_lt (by nlinarith [mul_self_nonneg L.ball.r]) (by simp [P60]; positivity) hn h1
    · simp only [mkLF]
      have : ((3 * d.D * d.D).toNat : Int) ≤ ((4 * d.Dm.toNat * n : Nat) : Int) := by
        rw [Int.toNat_of_nonneg (by positivity)]; push_cast; rw [hDmc, hn]; exact h2
      exact_mod_cast this
    · simp only [mkLF]
      rw [← Nat.cast_le (α := Int)]
      push_cast
      rw [distP_lin2 _ _ _ _ _ hDn, hDc, hn, hDmc, Int.toNat_of_nonneg (by positivity)]
      exact h4
    · simp only [toI_pn]; exact h5

theorem survLeaf_children (L : Leaf) (d : LD) (hs : survLeaf L d = L.lines.map (fun l => (l.c1, l.c2)))
    (c1 c2 : Int) (hn : 0 < c1 ∨ (c1 = 0 ∧ 0 < c2)) (h1 : c1.natAbs ≤ L.e1) (h2 : c2.natAbs ≤ L.e2)
    (hk : keep2F L d.bp L.fast (pos c1) (neg c1) (pos c2) (neg c2) = true) :
    ∃ l ∈ L.lines, l.c1 = c1 ∧ l.c2 = c2 := by
  have hm : (c1, c2) ∈ survLeaf L d := by
    unfold survLeaf
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
    rcases hn with h0 | ⟨h0, h0'⟩
    · obtain ⟨e, a1, a2⟩ := pn_pos h0 h1
      right
      refine ⟨(c1.toNat, 0), mem_rangePP a1 a2, (pos c2, neg c2), ⟨mem_rangeZP (pn_inBox h2), ?_⟩, ?_⟩
      · rw [← e]; exact hk
      · rw [toI_nat0 _ h0, toI_pn]
    · subst h0
      obtain ⟨e, a1, a2⟩ := pn_pos h0' h2
      left
      refine ⟨(c2.toNat, 0), ⟨mem_rangePP a1 a2, ?_⟩, ?_⟩
      · rw [← e]; simpa [pos, neg] using hk
      · rw [toI_nat0 _ h0']
  rw [hs, List.mem_map] at hm
  obtain ⟨l, hl, e⟩ := hm
  simp only [Prod.mk.injEq] at e
  exact ⟨l, hl, e.1, e.2⟩

/-- **Leaf-level soundness.** If a child is a leaf accepted by `leafOK`, every normalised line class of the
leaf box that survives the integer tests `keepI2` is listed, and every listed line carries a valid resolution
(time witness, zero/duplicate entry, or found). -/
theorem leafOK_sound6 (P : Node3) (hD : 0 < P.D) (c : List Int) (N : Int) (L : Leaf) (h : leafOK P c N L = true) :
    (∀ c1 c2 : Int, (0 < c1 ∨ (c1 = 0 ∧ 0 < c2)) → c1.natAbs ≤ L.e1 → c2.natAbs ≤ L.e2 →
      keepI2 L (leafData P.b P.D L) c1 c2 → ∃ l ∈ L.lines, l.c1 = c1 ∧ l.c2 = c2) ∧
    (∀ l ∈ L.lines, resOK (lineVec (leafData P.b P.D L).bp l.c1 l.c2) l.res = true) := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  have hdD : 0 < (leafData P.b P.D L).D := by tauto
  have hF : mkLF L (leafData P.b P.D L) = L.fast := by tauto
  have hs : survLeaf L (leafData P.b P.D L) = L.lines.map (fun l => (l.c1, l.c2)) := by tauto
  have hpo : polyOK (leafData P.b P.D L).bp L = true := by tauto
  have hres : ∀ l ∈ L.lines, resOK (lineVec (leafData P.b P.D L).bp l.c1 l.c2) l.res = true := by tauto
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpo
  have hq : 0 < L.q := hpo.1.1.1
  have hpl : L.poly ≠ [] := by
    intro e; have := hpo.1.2; rw [e] at this; simp at this
  refine ⟨fun c1 c2 hn h1 h2 hk => survLeaf_children L _ hs c1 c2 hn h1 h2 ?_, hres⟩
  rw [← hF]
  exact keep2F_of_keepI2 L _ c1 c2 hdD (by simp [leafData]; exact hD.le) hq hpl hk

end Gen6

#print axioms Gen6.leafOK_sound6
