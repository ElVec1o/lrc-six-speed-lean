import LRSpectrumFull.Sext6.Gen6.LaneB.LineEq6

/-!
# Gen6 lane A: line-wise completeness for any prefix length (2026-12-10)

Generalisation of lane B's `lineSurv_mem` (prefix length 2, node level) to prefix length `L`
(`L = 4` top level, `L = 3` rep level). Built on lane B's generic specs (`lineBalls_spec`, `lineUH_spec`,
`lineUR_spec`, `uKeepW_eq`, ...), read-only.
-/

namespace Gen6.LB

open Gen6

theorem getD_snoc_lt (p : List (Nat × Nat)) (w : Nat × Nat) (i : Nat) (hi : i < p.length) :
    (p ++ [w]).getD i (0, 0) = p.getD i (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_snoc_eq (p : List (Nat × Nat)) (w : Nat × Nat) : (p ++ [w]).getD p.length (0, 0) = w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]; simp

theorem dotI_snocG (p : List (Nat × Nat)) (w : Nat × Nat) (v : List (Nat × Nat))
    (hv : v.length = p.length + 1) : dotI (p ++ [w]) v = dotI p v + pv w * pv (v.getD p.length (0, 0)) := by
  induction p generalizing v with
  | nil =>
    obtain ⟨v0, rfl⟩ := List.length_eq_one_iff.1 hv
    simp [dotI]
  | cons a p ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hv
      simp only [List.cons_append, dotI, List.length_cons, List.getD_cons_succ]
      rw [ih v hv]; ring

theorem lineQ_specG (p : List (Nat × Nat)) (L : Nat) (hp : p.length = L) (ts : List (Nat × Nat × Nat × Nat))
    (hts : ∀ t ∈ ts, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ L) :
    ∃ Cp Cn Bp Bn Ap An : Nat, (∀ {α : Sort _} (k : Nat → Nat → Nat → Nat → Nat → Nat → α),
      lineQ L p ts k = k Cp Cn Bp Bn Ap An) ∧
      ∀ w : Nat × Nat, quadI (p ++ [w]) ts =
        ((Cp : Int) - Cn) + ((Bp : Int) - Bn) * pv w + ((Ap : Int) - An) * pv w * pv w := by
  induction ts with
  | nil => exact ⟨0, 0, 0, 0, 0, 0, fun k => rfl, fun w => by simp [quadI]⟩
  | cons t ts ih =>
    have hts' : ∀ t ∈ ts, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ L := fun t' h => hts t' (List.mem_cons_of_mem _ h)
    obtain ⟨hij, hj2⟩ := hts t (List.mem_cons_self ..)
    have hgw : ∀ w : Nat × Nat, (p ++ [w]).getD L (0, 0) = w := by intro w; rw [← hp]; exact getD_snoc_eq p w
    have hgp : ∀ (w : Nat × Nat) (i : Nat), i < L → (p ++ [w]).getD i (0, 0) = p.getD i (0, 0) := by
      intro w i hi; exact getD_snoc_lt p w i (by omega)
    obtain ⟨Cp, Cn, Bp, Bn, Ap, An, he, hv⟩ := ih hts'
    by_cases h1 : t.2.2.2 = L
    · by_cases h2 : t.2.2.1 = L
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

theorem lineSurv_memG (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (p : List (Nat × Nat))
    (L : Nat) (hp : p.length = L)
    (hts : ∀ t ∈ F.adjT, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ L)
    (hab : F.ab.length = L + 1)
    (hbs : ∀ bl ∈ F.bs, bl.1.length = L + 1 ∧ (bl.1.getD L (0, 0)).2 = 0)
    (hD : 0 < F.D)
    (hUy : F.uy = J.map fun q => q.2.map fun x => (pos x, neg x))
    (hUb : F.ub = b.map fun row => J.map fun q => (pos (row.getD q.1 0), neg (row.getD q.1 0)))
    (hb3 : b.length = L + 1) (hJ3 : ∀ q ∈ J, q.2.length = L + 1)
    (ws : List (Nat × Nat)) (w : Nat × Nat) (hw : w ∈ ws) (hcan : w.1 = 0 ∨ w.2 = 0)
    (hk : keepF b J F (p ++ [w]) = true) :
    p.map toI ++ [toI w] ∈ lineSurv F p ws := by
  set c := p ++ [w] with hc
  have hcl : c.length = L + 1 := by simp [c, hp]
  obtain ⟨Cp, Cn, Bp, Bn, Ap, An, hQ, hQv⟩ := lineQ_specG p L hp F.adjT hts
  obtain ⟨abp, abn, habv, hSD⟩ := splitDot_spec p F.ab
  obtain ⟨bls, hLB, hbl⟩ := lineBalls_spec p F.bs
  obtain ⟨hs, hUH, hhs⟩ := lineUH_spec p F.uy
  obtain ⟨rs, hUR, hrl, hrv⟩ := lineUR_spec p L (hs.map (·.1)) (hs.map (·.2)) 0 F.ub
  -- unfold the line checker
  unfold lineSurv
  simp only [force_eq]
  rw [hp]
  rw [hQ]
  try simp only [force_eq]
  rw [hSD, hLB, hUH, hUR]
  simp only [lineSurv.lineOut, List.mem_map, List.mem_filter]
  refine ⟨w, ⟨hw, ?_⟩, rfl⟩
  -- the point test
  obtain ⟨Np, Nn, hNv, hqP⟩ := quadP_spec c F.adjT
  obtain ⟨Ap', An', hAv, hdP⟩ := dotP_spec c F.ab
  simp only [keepF, force_eq] at hk
  rw [hqP] at hk
  try simp only [force_eq] at hk
  rw [hdP] at hk
  simp only [keepL, kw0, kw1, kwA, kwW, kwNp, kwNn, kwN, kwR1, kwR2, kwR3, kwR4, kwS, force_eq]
  -- values
  have hN : (Np : Int) - Nn =
      ((Cp + (Bp * w.1 + Bn * w.2) + Ap * ((w.1 + w.2) * (w.1 + w.2)) : Nat) : Int) -
      ((Cn + (Bp * w.2 + Bn * w.1) + An * ((w.1 + w.2) * (w.1 + w.2)) : Nat) : Int) := by
    rw [hNv, hQv w]
    have e := pv_canon w hcan
    push_cast at e ⊢
    rw [e]; simp only [pv]; ring
  have hgcd : gcdP c = Nat.gcd (gcdP p) (w.1 + w.2) := gcdP_snoc p w
  have hR : distP Ap' An' F.D =
      distP (abp + ((F.ab.getD p.length (0, 0)).1 * w.1 + (F.ab.getD p.length (0, 0)).2 * w.2))
        (abn + ((F.ab.getD p.length (0, 0)).1 * w.2 + (F.ab.getD p.length (0, 0)).2 * w.1)) F.D := by
    apply distP_congr _ _ _ _ _ hD
    rw [hAv, hc, dotI_snocG p w F.ab (by rw [hp]; exact hab), ← habv]
    simp only [pv]; push_cast; ring
  -- S
  have hS : ∀ N : Nat, F.bs.all (sSurvG F.SD F.p3D N c) = bls.all (sSurvW F.SD F.p3D N w.1 w.2) := by
    intro N
    refine all_forall₂_mem hbl _ _ fun bl x hbm ⟨hx1, hx2, hx3⟩ => ?_
    obtain ⟨hl3, hz⟩ := hbs bl hbm
    obtain ⟨sp, sn, hsv, hsd⟩ := dotP_spec c bl.1
    have hd : distP sp sn 1099511627776 =
        distP (x.1 + x.2.2.1 * w.1) (x.2.1 + x.2.2.1 * w.2) 1099511627776 := by
      apply distP_congr _ _ _ _ _ (by norm_num)
      rw [hsv, hc, dotI_snocG p w bl.1 (by rw [hp]; exact hl3)]
      rw [hp] at hx2
      have : pv (bl.1.getD L (0, 0)) = (x.2.2.1 : Int) := by simp only [pv, hz, hx2]; simp
      rw [hp, this, ← hx1]; simp only [pv]; push_cast; ring
    simp only [sSurvG, sSurvW, force_eq]
    rw [hsd, hx3]
    simp only [force_eq, Nat.add_eq, Nat.mul_eq]
    rw [hd]
  -- U
  have hHs : hs.map (fun h => pv h.1 + pv h.2 * pv w) = J.map fun q => dot q.2 (c.map toI) := by
    have e1 := map_forall₂_mem hhs (fun y => dotI c y) (fun h => pv h.1 + pv h.2 * pv w)
      (fun y h hy ⟨h1, h2⟩ => by
        dsimp only
        have hy3 : y.length = p.length + 1 := by
          rw [hp]
          rw [hUy] at hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; simp [hJ3 q hq]
        rw [hc, dotI_snocG p w y hy3, h1, h2]; ring)
    rw [← e1, hUy, List.map_map]
    apply List.map_congr_left
    intro q _; exact dotI_pairs c q.2
  have hU : uKeepW hs rs (w.1, w.2) = uKeep b J (c.map toI) := by
    apply uKeepW_eq
    · have := forall₂_length hhs; rw [hUy, List.length_map] at this; exact this.symm
    · simp only [sAddMul_eq, List.map_map, Function.comp_def, pv_sAdd]
      exact hHs
    · simp only [sAddMul_eq, List.map_map, Function.comp_def, pv_sAdd]
      have hubl : F.ub.length = L + 1 := by rw [hUb, List.length_map, hb3]
      apply List.ext_getElem
      · simp [hrl, hubl, hcl]
      · intro m h1 h2
        have hm : m < L + 1 := by simpa [hrl, hubl] using h1
        obtain ⟨r1, r2⟩ := hrv m (by rw [hubl]; exact hm)
        simp only [List.getElem_map, List.getElem_range]
        have eg : rs[m] = rs.getD m ((0, 0), (0, 0)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrl, hubl]; exact hm)]; rfl
        rw [eg, r1, r2]
        have hrow : (F.ub.getD m []).map pv = J.map fun q => (b.getD m []).getD q.1 0 := by
          rw [hUb, List.getD_eq_getElem?_getD, List.getElem?_map]
          rw [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem (by rw [hb3]; exact hm)]
          simp [List.map_map, Function.comp_def, pv_pair]
        have hcomb := dotI_comb hs (F.ub.getD m []) (pv w)
        rw [hrow, hHs] at hcomb
        rw [← hcomb]
        rw [Nat.zero_add]
        have key : pv (if m = L then ((0 : Nat), (0 : Nat)) else p.getD m (0, 0)) +
            ((if m = L then 1 else 0) : Int) * pv w = (List.map toI c).getD m 0 := by
          rw [hc]; conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_map]
          by_cases hmL : m = L
          · subst hmL
            rw [List.getElem?_append_right (by omega)]
            simp [hp, pv, toI_eq]
          · rw [if_neg hmL, if_neg hmL, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
            cases p[m]? <;> simp [pv, toI_eq]
        rw [← key]; ring
  -- assemble
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hk ⊢
  rw [← hS, hU, ← hgcd, ← hR]
  generalize Cp + (Bp * w.1 + Bn * w.2) + Ap * ((w.1 + w.2) * (w.1 + w.2)) = P' at hN ⊢
  generalize Cn + (Bp * w.2 + Bn * w.1) + An * ((w.1 + w.2) * (w.1 + w.2)) = Q' at hN ⊢
  have hb1 : P'.blt Q' = Np.blt Nn := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]; omega
  by_cases hlt : Np < Nn
  · rw [hb1]; simp [Nat.blt_eq, hlt]
  · have hsub : P' - Q' = Np - Nn := by omega
    rw [hb1, hsub]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hk ⊢
    tauto

end Gen6.LB
