import LRSpectrumFull.Sext6.Gen6.LaneB.LeafExc6
import LRSpectrumFull.Sext6.Gen5.Sort
import LRSpectrumFull.Sext6.Gen5.Sym

/-!
# Lane B, n = 6: the U normal form for any number `d` of basis rows (node: d = 3, leaf: d = 2)   (2026-12-10)
Port of Gen5 `Ub5` / `UbGen` to `Fin 6` and the Gen6 checker definitions (`uKeep`, `signFirst`, `nonincAbs`).
-/

namespace Gen6

open Matrix

def JOKg6 (d : ℕ) (b : List (List Int)) (J : List (Nat × List Int)) : Prop :=
  (∀ p ∈ J, vecMat p.2 b = unitVec 6 p.1 ∧ p.2.length = d ∧ p.1 < 6) ∧ (J.map Prod.fst).Nodup

def ext6 (h : Fin 6 → ℤ) (l : ℕ) : ℤ := if hl : l < 6 then h ⟨l, hl⟩ else 0

/-- the class `b h` as a list -/
def cls6 (b : List (List Int)) (d : ℕ) (h : Fin 6 → ℤ) : List Int := List.ofFn fun i : Fin d => (LM b d 6 *ᵥ h) i

@[simp] theorem cls6_length (b : List (List Int)) (d : ℕ) (h : Fin 6 → ℤ) : (cls6 b d h).length = d := by
  simp [cls6]

theorem cls6_getD (b : List (List Int)) (d : ℕ) (hb : b.length = d) (h : Fin 6 → ℤ) (i : ℕ) :
    (cls6 b d h).getD i 0 = ∑ l : Fin 6, (b.getD i []).getD l 0 * h l := by
  by_cases hi : i < d
  · rw [List.getD_eq_getElem?_getD, cls6, List.getElem?_ofFn]
    simp [hi, mulVec, dotProduct, LM]
  · have : b.getD i [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [cls6_length]; omega : (cls6 b d h).length ≤ i)]
    simp

theorem dotJ_gen6 {d : ℕ} (hd : 0 < d) (b : List (List Int)) (hb3 : b.length = d) (hrow : ∀ r ∈ b, r.length = 6)
    (y : List Int) (j : ℕ) (hy : vecMat y b = unitVec 6 j) (hy3 : y.length = d) (hj : j < 6)
    (h : Fin 6 → ℤ) : dot y (cls6 b d h) = h ⟨j, hj⟩ := by
  have hh : (b.headD []).length = 6 := by
    cases b with
    | nil => simp at hb3; omega
    | cons r rs => exact hrow r (by simp)
  -- column sums
  have hcol : ∀ l : Fin 6, ∑ i : Fin d, y.getD i 0 * (b.getD i []).getD l 0 = if (l : ℕ) = j then 1 else 0 := by
    intro l
    have e := congrArg (fun L => L.getD l 0) hy
    simp only at e
    have hcl : (col b l).length = d := by simp [col, hb3]
    rw [show (vecMat y b).getD l 0 = dot y (col b l) by
      simp only [vecMat, hh]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l.2]; rfl] at e
    rw [dot_comm6, dot_prefix6 _ _ (m := d) hy3] at e
    rw [show (unitVec 6 j).getD l 0 = if (l : ℕ) = j then 1 else 0 by
      simp [unitVec, List.getD_eq_getElem?_getD, List.getElem?_range l.2]] at e
    rw [← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < b.length := by rw [hb3]; exact i.2
    simp [col, List.getD_eq_getElem?_getD, hi, mul_comm]
  rw [dot_prefix6 _ _ (m := d) (by simp)]
  simp only [cls6_getD b d hb3, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hcol]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro l _ hl; rw [if_neg]; · simp
    intro h'; exact hl (Fin.ext h')
  · simp

theorem nonincAbs_of6 : ∀ (l : List Int),
    (∀ k, k + 1 < l.length → (l.getD (k + 1) 0).natAbs ≤ (l.getD k 0).natAbs) → nonincAbs l = true
  | [] , _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [nonincAbs, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h 0 (by simp), nonincAbs_of6 (b :: rest) fun k hk => ?_⟩
    have := h (k + 1) (by simp at hk ⊢; omega)
    simpa using this

theorem signFirst_cases6 (l : List Int) : signFirst l = 0 ∨ signFirst l = 1 ∨ signFirst l = -1 := by
  induction l with
  | nil => simp [signFirst]
  | cons x xs ih =>
    simp only [signFirst]
    split_ifs <;> simp_all

theorem dot_map_map6 {α : Type} : ∀ (J : List α) (f g : α → Int),
    dot (J.map f) (J.map g) = (J.map fun p => f p * g p).sum
  | [], _, _ => rfl
  | a :: J, f, g => by simp [dot, dot_map_map6 J f g]

theorem redJ_gen6 {d : ℕ} (hd : 0 < d) (b : List (List Int)) (hb3 : b.length = d) (hrow : ∀ r ∈ b, r.length = 6)
    (J : List (Nat × List Int)) (hJ : JOKg6 d b J) (h : Fin 6 → ℤ) (i : ℕ) :
    (cls6 b d h).getD i 0 - dot (J.map fun p => dot p.2 (cls6 b d h)) (J.map fun p => (b.getD i []).getD p.1 0) =
      ∑ l : Fin 6, if (l : ℕ) ∈ J.map Prod.fst then 0 else (b.getD i []).getD l 0 * h l := by
  have hm : (J.map fun p => dot p.2 (cls6 b d h)) = J.map fun p => ext6 h p.1 := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨hy, hy3, hj⟩ := hJ.1 p hp
    rw [dotJ_gen6 hd b hb3 hrow p.2 p.1 hy hy3 hj h, ext6, dif_pos hj]
  rw [hm, dot_map_map6]
  have hsum : (J.map fun p => ext6 h p.1 * (b.getD i []).getD p.1 0).sum =
      ∑ l ∈ (J.map Prod.fst).toFinset, ext6 h l * (b.getD i []).getD l 0 := by
    rw [List.sum_toFinset _ hJ.2, List.map_map]; rfl
  rw [hsum]
  have hsub : ∀ l ∈ (J.map Prod.fst).toFinset, l < 6 := by
    intro l hl
    simp only [List.mem_toFinset, List.mem_map] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    exact (hJ.1 p hp).2.2
  have e1 : ∑ l ∈ (J.map Prod.fst).toFinset, ext6 h l * (b.getD i []).getD l 0 =
      ∑ l : Fin 6, if (l : ℕ) ∈ J.map Prod.fst then (b.getD i []).getD l 0 * h l else 0 := by
    have e2 : (∑ l : Fin 6, if (l : ℕ) ∈ J.map Prod.fst then (b.getD i []).getD l 0 * h l else 0) =
        ∑ l ∈ Finset.range 6, if l ∈ J.map Prod.fst then (b.getD i []).getD l 0 * ext6 h l else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun l => if l ∈ J.map Prod.fst then (b.getD i []).getD l 0 * ext6 h l else 0)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [ext6, l.2]
    rw [e2, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr
    · ext l; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · intro h; exact ⟨hsub l (List.mem_toFinset.2 h), h⟩
      · rintro ⟨-, h⟩; exact h
    · intro l _; ring
  rw [e1, cls6_getD b d hb3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- **U normal form exists (any `d`).** -/
theorem u_wlog_gen6 {d : ℕ} (hd : 0 < d) (b : List (List Int)) (hb3 : b.length = d) (hrow : ∀ r ∈ b, r.length = 6)
    (J : List (Nat × List Int)) (hJ : JOKg6 d b J) (x : Fin 6 → ℤ) :
    ∃ g : Gen5.Flag.SP 6, (∀ w : Fin 6 → ℤ, (∀ p ∈ J, ext6 w p.1 = 0) → g.act w = w) ∧
      uKeep b J ((cls6 b d (g.act x))) = true := by
  classical
  set S : List ℕ := J.map Prod.fst
  set m := J.length
  have hlt : ∀ k : Fin m, (J.get k).1 < 6 := fun k => (hJ.1 _ (List.get_mem J k)).2.2
  set js : Fin m → Fin 6 := fun k => ⟨(J.get k).1, hlt k⟩
  have hinj : Function.Injective js := by
    intro a b hab
    have h1 : (J.map Prod.fst).get ⟨a, by simp [m]⟩ = (J.map Prod.fst).get ⟨b, by simp [m]⟩ := by
      simpa [js, Fin.ext_iff] using hab
    have := hJ.2.get_inj_iff.1 h1
    exact Fin.ext (by simpa using this)
  have hrange : ∀ i : Fin 6, i ∈ Set.range js ↔ (i : ℕ) ∈ S := by
    intro i; constructor
    · rintro ⟨k, rfl⟩; simp only [S, List.mem_map]; exact ⟨J.get k, List.get_mem J k, rfl⟩
    · intro hi
      simp only [S, List.mem_map] at hi
      obtain ⟨p, hp, hpi⟩ := hi
      obtain ⟨k, hk⟩ := List.get_of_mem hp
      refine ⟨k, Fin.ext ?_⟩
      show (J.get k).1 = (i : ℕ)
      rw [hk, hpi]
  obtain ⟨π, hπfix, hπsort⟩ := Gen5.Sort.exists_sorting_perm js hinj x
  have hπS : ∀ i : Fin 6, (i : ℕ) ∈ S → ((π i : Fin 6) : ℕ) ∈ S := by
    intro i hi
    by_contra hn
    have h1 := hπfix (π i) (by rw [hrange]; exact hn)
    have : π i = i := π.injective h1
    rw [this] at hn; exact hn hi
  -- the reduced part and its sign
  set red := fun y : Fin 6 → ℤ => (List.range (cls6 b d y).length).map fun i =>
    (cls6 b d y).getD i 0 -
      dot (J.map fun p => dot p.2 (cls6 b d y))
        (J.map fun p => (b.getD i []).getD p.1 0)
  set sg := signFirst (red x)
  set τ : ℤ := if sg = 0 then 1 else sg
  set sgn : Fin 6 → ℤ := fun i => if (i : ℕ) ∈ S ∧ τ * x (π i) < 0 then -1 else 1
  let g : Gen5.Flag.SP 6 := ⟨π, sgn, fun i => by simp only [sgn]; split_ifs <;> norm_num⟩
  have hgx_off : ∀ l : Fin 6, (l : ℕ) ∉ S → g.act x l = x l := by
    intro l hl
    have : π l = l := hπfix l (by rw [hrange]; exact hl)
    simp [Gen5.Flag.SP.act, g, sgn, hl, this]
  refine ⟨g, fun w hw => ?_, ?_⟩
  · funext i
    by_cases hi : (i : ℕ) ∈ S
    · have h0 : ∀ j : Fin 6, (j : ℕ) ∈ S → w j = 0 := by
        intro j hj
        simp only [S, List.mem_map] at hj
        obtain ⟨p, hp, hpj⟩ := hj
        have := hw p hp
        rw [ext6, dif_pos (by rw [hpj]; exact j.2)] at this
        rwa [show (⟨p.1, _⟩ : Fin 6) = j from Fin.ext hpj] at this
      simp [Gen5.Flag.SP.act, g, h0 i hi, h0 _ (hπS i hi)]
    · have : π i = i := hπfix i (by rw [hrange]; exact hi)
      simp [Gen5.Flag.SP.act, g, sgn, hi, this]
  · -- `red` is unchanged
    have hred : red (g.act x) = red x := by
      simp only [red, cls6_length]
      apply List.map_congr_left
      intro i _
      rw [redJ_gen6 hd b hb3 hrow J hJ, redJ_gen6 hd b hb3 hrow J hJ]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rfl
      · rw [hgx_off l h]
    have hhs : (J.map fun p => dot p.2 (cls6 b d (g.act x))) =
        J.map fun p => ext6 (g.act x) p.1 := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨hy, hy3, hj⟩ := hJ.1 p hp
      rw [dotJ_gen6 hd b hb3 hrow p.2 p.1 hy hy3 hj, ext6, dif_pos hj]
    -- each entry: `τ * entry ≥ 0`
    have hsign : ∀ p ∈ J, 0 ≤ τ * ext6 (g.act x) p.1 := by
      intro p hp
      have hj := (hJ.1 p hp).2.2
      have hpS : ((⟨p.1, hj⟩ : Fin 6) : ℕ) ∈ S := List.mem_map.2 ⟨p, hp, rfl⟩
      rw [ext6, dif_pos hj]
      simp only [Gen5.Flag.SP.act, g, sgn]
      split_ifs with h
      · nlinarith [h.2]
      · push_neg at h; have := h hpS; nlinarith
      all_goals simp_all
    have hnon : nonincAbs (J.map fun p => ext6 (g.act x) p.1) = true := by
      apply nonincAbs_of6
      intro k hk
      simp only [List.length_map] at hk
      have e : ∀ k' (hk' : k' < m), (J.map fun p => ext6 (g.act x) p.1).getD k' 0 =
          g.act x (js ⟨k', hk'⟩) := by
        intro k' hk'
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk']
        simp only [Option.map_some, Option.getD_some, ext6]
        rw [dif_pos (show J[k'].1 < 6 from hlt ⟨k', hk'⟩)]; rfl
      rw [e (k + 1) hk, e k (by omega)]
      have hs1 : ∀ i, |g.act x i| = |x (π i)| := by
        intro i; simp only [Gen5.Flag.SP.act, g, sgn]; split_ifs <;> simp [abs_neg]
      have := hπsort ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      rw [← hs1, ← hs1] at this
      zify; exact this
    -- assemble `uKeep`
    unfold uKeep
    split
    · rfl
    · have hsg : signFirst (red (g.act x)) = sg := by rw [hred]
      simp only [red] at hsg
      dsimp only
      rw [hsg, hhs]
      simp only [Bool.and_eq_true, hnon, and_true]
      rcases signFirst_cases6 (red x) with h0 | h1 | h1
      · have hz : sg = 0 := h0
        have hτ : τ = 1 := by simp only [τ, hz, if_true]
        rw [hz]
        simp only [if_true, Bool.or_eq_true, List.all_eq_true, List.mem_map, decide_eq_true_eq]
        left
        rintro _ ⟨p, hp, rfl⟩
        have := hsign p hp; rw [hτ, one_mul] at this; exact this
      · have hz : sg = 1 := h1
        have hτ : τ = 1 := by simp only [τ, hz]; rfl
        rw [hz]
        simp only [one_ne_zero, if_false, List.all_eq_true, List.mem_map, decide_eq_true_eq]
        rintro _ ⟨p, hp, rfl⟩
        have := hsign p hp; rw [hτ] at this; exact this
      · have hz : sg = -1 := h1
        have hτ : τ = -1 := by simp only [τ, hz]; rfl
        rw [hz]
        simp only [show (-1 : ℤ) ≠ 0 by norm_num, if_false, List.all_eq_true, List.mem_map, decide_eq_true_eq]
        rintro _ ⟨p, hp, rfl⟩
        have := hsign p hp; rw [hτ] at this; exact this

end Gen6

#print axioms Gen6.u_wlog_gen6
