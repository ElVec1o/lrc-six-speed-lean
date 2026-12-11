import LRSpectrumFull.Sext6.Gen5.Sym
import LRSpectrumFull.Sext6.Gen5.Sort

/-!
# Gen5: the U normal form (FABLE_STAGE3 §3.1) for flags through a certified rep (n = 5)   (2026-12-10)
-/

namespace Gen5

open Matrix

/-- `J` data as checked: `yᵀ b = e_j`, `|y| = 3`, `j < 5`, distinct `j`. -/
def JOK (b : List (List Int)) (J : List (Nat × List Int)) : Prop :=
  (∀ p ∈ J, vecMat p.2 b = unitVec 5 p.1 ∧ p.2.length = 3 ∧ p.1 < 5) ∧ (J.map Prod.fst).Nodup

theorem nonincAbs_of : ∀ (l : List Int),
    (∀ k, k + 1 < l.length → (l.getD (k + 1) 0).natAbs ≤ (l.getD k 0).natAbs) → nonincAbs l = true
  | [] , _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [nonincAbs, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h 0 (by simp), nonincAbs_of (b :: rest) fun k hk => ?_⟩
    have := h (k + 1) (by simp at hk ⊢; omega)
    simpa using this

theorem signFirst_cases (l : List Int) : signFirst l = 0 ∨ signFirst l = 1 ∨ signFirst l = -1 := by
  induction l with
  | nil => simp [signFirst]
  | cons x xs ih =>
    simp only [signFirst]
    split_ifs <;> simp_all

/-- (A) the `y`-coordinate of the class is the `j`-entry of the vector. -/
theorem dotJ (b : List (List Int)) (hb3 : b.length = 3) (hrow : ∀ r ∈ b, r.length = 5)
    (y : List Int) (j : ℕ) (hy : vecMat y b = unitVec 5 j) (hy3 : y.length = 3) (hj : j < 5)
    (h : Fin 5 → ℤ) :
    dot y [(M3 b *ᵥ h) 0, (M3 b *ᵥ h) 1, (M3 b *ᵥ h) 2] = h ⟨j, hj⟩ := by
  obtain ⟨r0, r1, r2, rfl⟩ := List.length_eq_three.1 hb3
  obtain ⟨y0, y1, y2, rfl⟩ := List.length_eq_three.1 hy3
  have l0 : r0.length = 5 := hrow r0 (by simp)
  have hl : ∀ l : Fin 5, y0 * r0.getD l 0 + y1 * r1.getD l 0 + y2 * r2.getD l 0 =
      if (l : ℕ) = j then 1 else 0 := by
    intro l
    have := congrArg (fun L => L.getD l 0) hy
    simp only [vecMat, unitVec, List.headD, l0, col] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
    simp [List.getElem?_range, l.2, dot] at this
    rw [← this]; simp only [List.getD_eq_getElem?_getD]; ring
  have e : dot [y0, y1, y2] [(M3 [r0, r1, r2] *ᵥ h) 0, (M3 [r0, r1, r2] *ᵥ h) 1, (M3 [r0, r1, r2] *ᵥ h) 2] =
      ∑ l : Fin 5, (y0 * r0.getD l 0 + y1 * r1.getD l 0 + y2 * r2.getD l 0) * h l := by
    simp [dot, mulVec, dotProduct, M3, Fin.sum_univ_five]; ring
  rw [e]
  simp only [hl, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro l _ hl'; rw [if_neg]; intro h'; exact hl' (Fin.ext h')
  · simp

theorem dot_map_map {α : Type} : ∀ (J : List α) (f g : α → Int),
    dot (J.map f) (J.map g) = (J.map fun p => f p * g p).sum
  | [], _, _ => rfl
  | a :: J, f, g => by simp [dot, dot_map_map J f g]

/-- extension of a `Fin 5` vector by zero -/
def ext5 (h : Fin 5 → ℤ) (l : ℕ) : ℤ := if hl : l < 5 then h ⟨l, hl⟩ else 0

/-- (B) the reduced part of the class only sees the non-`J` coordinates. -/
theorem redJ (b : List (List Int)) (hb3 : b.length = 3) (hrow : ∀ r ∈ b, r.length = 5)
    (J : List (Nat × List Int)) (hJ : JOK b J) (h : Fin 5 → ℤ) (i : ℕ) :
    [(M3 b *ᵥ h) 0, (M3 b *ᵥ h) 1, (M3 b *ᵥ h) 2].getD i 0 -
        dot (J.map fun p => dot p.2 [(M3 b *ᵥ h) 0, (M3 b *ᵥ h) 1, (M3 b *ᵥ h) 2])
          (J.map fun p => (b.getD i []).getD p.1 0) =
      ∑ l : Fin 5, if (l : ℕ) ∈ J.map Prod.fst then 0 else (b.getD i []).getD l 0 * h l := by
  have hm : (J.map fun p => dot p.2 [(M3 b *ᵥ h) 0, (M3 b *ᵥ h) 1, (M3 b *ᵥ h) 2]) =
      J.map fun p => ext5 h p.1 := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨hy, hy3, hj⟩ := hJ.1 p hp
    rw [dotJ b hb3 hrow p.2 p.1 hy hy3 hj h, ext5, dif_pos hj]
  rw [hm, dot_map_map]
  have hsum : (J.map fun p => ext5 h p.1 * (b.getD i []).getD p.1 0).sum =
      ∑ l ∈ (J.map Prod.fst).toFinset, ext5 h l * (b.getD i []).getD l 0 := by
    rw [List.sum_toFinset _ hJ.2, List.map_map]; rfl
  rw [hsum]
  have hsub : ∀ l ∈ (J.map Prod.fst).toFinset, l < 5 := by
    intro l hl
    simp only [List.mem_toFinset, List.mem_map] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    exact (hJ.1 p hp).2.2
  have e1 : ∑ l ∈ (J.map Prod.fst).toFinset, ext5 h l * (b.getD i []).getD l 0 =
      ∑ l : Fin 5, if (l : ℕ) ∈ J.map Prod.fst then (b.getD i []).getD l 0 * h l else 0 := by
    have e2 : (∑ l : Fin 5, if (l : ℕ) ∈ J.map Prod.fst then (b.getD i []).getD l 0 * h l else 0) =
        ∑ l ∈ Finset.range 5, if l ∈ J.map Prod.fst then (b.getD i []).getD l 0 * ext5 h l else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun l => if l ∈ J.map Prod.fst then (b.getD i []).getD l 0 * ext5 h l else 0)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [ext5, l.2]
    rw [e2, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr
    · ext l; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · intro h; exact ⟨hsub l (List.mem_toFinset.2 h), h⟩
      · rintro ⟨-, h⟩; exact h
    · intro l _; ring
  rw [e1]
  have ec : [(M3 b *ᵥ h) 0, (M3 b *ᵥ h) 1, (M3 b *ᵥ h) 2].getD i 0 =
      ∑ l : Fin 5, (b.getD i []).getD l 0 * h l := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi
    · simp [mulVec, dotProduct, M3]
    · simp [mulVec, dotProduct, M3]
    · simp [mulVec, dotProduct, M3]
    · have : b.getD i [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : [(M3 b *ᵥ h) 0, (M3 b *ᵥ h) 1, (M3 b *ᵥ h) 2].length ≤ i)]
  rw [ec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- **U normal form exists.** For any vector `x` (the next flag vector), some signed permutation supported on the
`J` coordinates puts the class into U-normal form, and fixes every vector vanishing on `J`. -/
theorem u_wlog (b : List (List Int)) (hb3 : b.length = 3) (hrow : ∀ r ∈ b, r.length = 5)
    (J : List (Nat × List Int)) (hJ : JOK b J) (x : Fin 5 → ℤ) :
    ∃ g : Flag.SP 5, (∀ w : Fin 5 → ℤ, (∀ p ∈ J, ext5 w p.1 = 0) → g.act w = w) ∧
      uKeep b J [(M3 b *ᵥ g.act x) 0, (M3 b *ᵥ g.act x) 1, (M3 b *ᵥ g.act x) 2] = true := by
  classical
  set S : List ℕ := J.map Prod.fst
  set m := J.length
  have hlt : ∀ k : Fin m, (J.get k).1 < 5 := fun k => (hJ.1 _ (List.get_mem J k)).2.2
  set js : Fin m → Fin 5 := fun k => ⟨(J.get k).1, hlt k⟩
  have hinj : Function.Injective js := by
    intro a b hab
    have h1 : (J.map Prod.fst).get ⟨a, by simp [m]⟩ = (J.map Prod.fst).get ⟨b, by simp [m]⟩ := by
      simpa [js, Fin.ext_iff] using hab
    have := hJ.2.get_inj_iff.1 h1
    exact Fin.ext (by simpa using this)
  have hrange : ∀ i : Fin 5, i ∈ Set.range js ↔ (i : ℕ) ∈ S := by
    intro i; constructor
    · rintro ⟨k, rfl⟩; simp only [S, List.mem_map]; exact ⟨J.get k, List.get_mem J k, rfl⟩
    · intro hi
      simp only [S, List.mem_map] at hi
      obtain ⟨p, hp, hpi⟩ := hi
      obtain ⟨k, hk⟩ := List.get_of_mem hp
      refine ⟨k, Fin.ext ?_⟩
      show (J.get k).1 = (i : ℕ)
      rw [hk, hpi]
  obtain ⟨π, hπfix, hπsort⟩ := Sort.exists_sorting_perm js hinj x
  have hπS : ∀ i : Fin 5, (i : ℕ) ∈ S → ((π i : Fin 5) : ℕ) ∈ S := by
    intro i hi
    by_contra hn
    have h1 := hπfix (π i) (by rw [hrange]; exact hn)
    have : π i = i := π.injective h1
    rw [this] at hn; exact hn hi
  -- the reduced part and its sign
  set red := fun y : Fin 5 → ℤ => (List.range [(M3 b *ᵥ y) 0, (M3 b *ᵥ y) 1, (M3 b *ᵥ y) 2].length).map fun i =>
    [(M3 b *ᵥ y) 0, (M3 b *ᵥ y) 1, (M3 b *ᵥ y) 2].getD i 0 -
      dot (J.map fun p => dot p.2 [(M3 b *ᵥ y) 0, (M3 b *ᵥ y) 1, (M3 b *ᵥ y) 2])
        (J.map fun p => (b.getD i []).getD p.1 0)
  set sg := signFirst (red x)
  set τ : ℤ := if sg = 0 then 1 else sg
  set sgn : Fin 5 → ℤ := fun i => if (i : ℕ) ∈ S ∧ τ * x (π i) < 0 then -1 else 1
  let g : Flag.SP 5 := ⟨π, sgn, fun i => by simp only [sgn]; split_ifs <;> norm_num⟩
  have hgx_off : ∀ l : Fin 5, (l : ℕ) ∉ S → g.act x l = x l := by
    intro l hl
    have : π l = l := hπfix l (by rw [hrange]; exact hl)
    simp [Flag.SP.act, g, sgn, hl, this]
  refine ⟨g, fun w hw => ?_, ?_⟩
  · funext i
    by_cases hi : (i : ℕ) ∈ S
    · have h0 : ∀ j : Fin 5, (j : ℕ) ∈ S → w j = 0 := by
        intro j hj
        simp only [S, List.mem_map] at hj
        obtain ⟨p, hp, hpj⟩ := hj
        have := hw p hp
        rw [ext5, dif_pos (by rw [hpj]; exact j.2)] at this
        rwa [show (⟨p.1, _⟩ : Fin 5) = j from Fin.ext hpj] at this
      simp [Flag.SP.act, g, h0 i hi, h0 _ (hπS i hi)]
    · have : π i = i := hπfix i (by rw [hrange]; exact hi)
      simp [Flag.SP.act, g, sgn, hi, this]
  · -- `red` is unchanged
    have hred : red (g.act x) = red x := by
      simp only [red]
      apply List.map_congr_left
      intro i _
      rw [redJ b hb3 hrow J hJ, redJ b hb3 hrow J hJ]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rfl
      · rw [hgx_off l h]
    have hhs : (J.map fun p => dot p.2 [(M3 b *ᵥ g.act x) 0, (M3 b *ᵥ g.act x) 1, (M3 b *ᵥ g.act x) 2]) =
        J.map fun p => ext5 (g.act x) p.1 := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨hy, hy3, hj⟩ := hJ.1 p hp
      rw [dotJ b hb3 hrow p.2 p.1 hy hy3 hj, ext5, dif_pos hj]
    -- each entry: `τ * entry ≥ 0`
    have hsign : ∀ p ∈ J, 0 ≤ τ * ext5 (g.act x) p.1 := by
      intro p hp
      have hj := (hJ.1 p hp).2.2
      have hpS : ((⟨p.1, hj⟩ : Fin 5) : ℕ) ∈ S := List.mem_map.2 ⟨p, hp, rfl⟩
      rw [ext5, dif_pos hj]
      simp only [Flag.SP.act, g, sgn]
      split_ifs with h
      · nlinarith [h.2]
      · push_neg at h; have := h hpS; nlinarith
      all_goals simp_all
    have hnon : nonincAbs (J.map fun p => ext5 (g.act x) p.1) = true := by
      apply nonincAbs_of
      intro k hk
      simp only [List.length_map] at hk
      have e : ∀ k' (hk' : k' < m), (J.map fun p => ext5 (g.act x) p.1).getD k' 0 =
          g.act x (js ⟨k', hk'⟩) := by
        intro k' hk'
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk']
        simp only [Option.map_some, Option.getD_some, ext5]
        rw [dif_pos (show J[k'].1 < 5 from hlt ⟨k', hk'⟩)]; rfl
      rw [e (k + 1) hk, e k (by omega)]
      have hs1 : ∀ i, |g.act x i| = |x (π i)| := by
        intro i; simp only [Flag.SP.act, g, sgn]; split_ifs <;> simp [abs_neg]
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
      rcases signFirst_cases (red x) with h0 | h1 | h1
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

end Gen5
