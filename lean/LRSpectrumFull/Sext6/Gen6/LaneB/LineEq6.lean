import LRSpectrumFull.Sext6.Gen6.LaneB.LineAux6

/-!
# Lane B, n = 6: a class passing `keepF` survives the line-wise checker   (2026-12-10)

`lineSurv_mem`: for a node-level fast record `F` (adjT terms `i ≤ j ≤ 2`, `ab` of length 3, ball bases of
length 3 with nonnegative last entry, U data built from `b, J` as in `mkNF`), a 2-prefix `p` and a canonical
pair `w ∈ ws`, `keepF b J F (p ++ [w]) = true` implies that the class `p ++ [w]` is listed by `lineSurv F p ws`.
-/

namespace Gen6.LB

open Gen6

theorem pv_canon (w : Nat × Nat) (h : w.1 = 0 ∨ w.2 = 0) :
    (((w.1 + w.2) * (w.1 + w.2) : Nat) : Int) = pv w * pv w := by
  rcases h with h | h <;> simp [pv, h]

theorem all_forall₂_mem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2)
    (f : α → Bool) (g : β → Bool) (hfg : ∀ a b, a ∈ l1 → R a b → f a = g b) : l1.all f = l2.all g := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.all_cons]
    rw [hfg _ _ (List.mem_cons_self ..) hr, ih (fun a b ha hab => hfg a b (List.mem_cons_of_mem _ ha) hab)]

theorem map_forall₂_mem {α β γ : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2)
    (f : α → γ) (g : β → γ) (hfg : ∀ a b, a ∈ l1 → R a b → f a = g b) : l1.map f = l2.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.map_cons]
    rw [hfg _ _ (List.mem_cons_self ..) hr, ih (fun a b ha hab => hfg a b (List.mem_cons_of_mem _ ha) hab)]

theorem pv_sAdd (a c w : Nat × Nat) :
    pv (a.1 + (c.1 * w.1 + c.2 * w.2), a.2 + (c.1 * w.2 + c.2 * w.1)) = pv a + pv c * pv w := by
  simp only [pv]; push_cast; ring

theorem lineSurv_mem (b : List (List Int)) (J : List (Nat × List Int)) (F : NF) (p : List (Nat × Nat))
    (hp : p.length = 2)
    (hts : ∀ t ∈ F.adjT, t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ 2)
    (hab : F.ab.length = 3)
    (hbs : ∀ bl ∈ F.bs, bl.1.length = 3 ∧ (bl.1.getD 2 (0, 0)).2 = 0)
    (hD : 0 < F.D)
    (hUy : F.uy = J.map fun q => q.2.map fun x => (pos x, neg x))
    (hUb : F.ub = b.map fun row => J.map fun q => (pos (row.getD q.1 0), neg (row.getD q.1 0)))
    (hb3 : b.length = 3) (hJ3 : ∀ q ∈ J, q.2.length = 3)
    (ws : List (Nat × Nat)) (w : Nat × Nat) (hw : w ∈ ws) (hcan : w.1 = 0 ∨ w.2 = 0)
    (hk : keepF b J F (p ++ [w]) = true) :
    p.map toI ++ [toI w] ∈ lineSurv F p ws := by
  set c := p ++ [w] with hc
  have hcl : c.length = 3 := by simp [c, hp]
  obtain ⟨Cp, Cn, Bp, Bn, Ap, An, hQ, hQv⟩ := lineQ_spec p hp F.adjT hts
  obtain ⟨abp, abn, habv, hSD⟩ := splitDot_spec p F.ab
  obtain ⟨bls, hLB, hbl⟩ := lineBalls_spec p F.bs
  obtain ⟨hs, hUH, hhs⟩ := lineUH_spec p F.uy
  obtain ⟨rs, hUR, hrl, hrv⟩ := lineUR_spec p 2 (hs.map (·.1)) (hs.map (·.2)) 0 F.ub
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
    rw [hAv, hc, dotI_snoc p hp w F.ab hab, ← habv]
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
      rw [hsv, hc, dotI_snoc p hp w bl.1 hl3]
      rw [hp] at hx2
      have : pv (bl.1.getD 2 (0, 0)) = (x.2.2.1 : Int) := by simp only [pv, hz, hx2]; simp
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
        have hy3 : y.length = 3 := by
          rw [hUy] at hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; simp [hJ3 q hq]
        rw [hc, dotI_snoc p hp w y hy3, h1, h2]; ring)
    rw [← e1, hUy, List.map_map]
    apply List.map_congr_left
    intro q _; exact dotI_pairs c q.2
  have hU : uKeepW hs rs (w.1, w.2) = uKeep b J (c.map toI) := by
    apply uKeepW_eq
    · have := forall₂_length hhs; rw [hUy, List.length_map] at this; exact this.symm
    · simp only [sAddMul_eq, List.map_map, Function.comp_def, pv_sAdd]
      exact hHs
    · simp only [sAddMul_eq, List.map_map, Function.comp_def, pv_sAdd]
      have hubl : F.ub.length = 3 := by rw [hUb, List.length_map, hb3]
      apply List.ext_getElem
      · simp [hrl, hubl, hcl]
      · intro m h1 h2
        have hm : m < 3 := by simpa [hrl, hubl] using h1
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
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · obtain ⟨p0, p1, hp'⟩ := List.length_eq_two.1 hp
          simp [hc, hp', toI_eq, pv]; ring
        · obtain ⟨p0, p1, hp'⟩ := List.length_eq_two.1 hp
          simp [hc, hp', toI_eq, pv]; ring
        · obtain ⟨p0, p1, hp'⟩ := List.length_eq_two.1 hp
          simp [hc, hp', toI_eq, pv]; ring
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

#print axioms Gen6.LB.lineSurv_mem
