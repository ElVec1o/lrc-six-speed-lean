import LRSpectrumFull.Sext6.Gen6.LaneA.Level6
import LRSpectrumFull.Sext6.Gen6.LaneA.MkNFVal
import LRSpectrumFull.Sext6.Gen6.FableP.Level3

/-!
# Gen6 lane A: the depth-1 node clause `HTopNode` (via `LFacts (0,5)`)   (2026-12-10)
-/

namespace Gen6.Top

open Matrix RealInnerProductSpace Gen6.Fast

def CL (c : Fin 5 → ℤ) : List Int := [c 0, c 1, c 2, c 3, c 4]

theorem VN_CL (c : Fin 5 → ℤ) : VN 5 (CL c) = c := by
  funext i; fin_cases i <;> rfl

theorem core_parts (T : TNode) (hT : nodeCore T = true) :
    (∀ bl ∈ T.balls, ballOK T.b T.D T.wn bl = true) ∧ 0 < rmaxOf T.balls ∧
    box1OK T (gram T.b) (rmaxOf T.balls) = true ∧
    mkNF lvlTop T.adj (matVec T.adj (matVec T.b T.e)) T.D 1 (rmaxOf T.balls) T.balls T.b [] = T.fast := by
  simp only [nodeCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, forceI_eq, beq_iff_eq] at hT
  exact ⟨hT.2.1.1.2, hT.2.1.2, hT.2.2.1, hT.2.2.2⟩

theorem top_ball (T : TNode) (hT : nodeCore T = true) (K : Submodule ℝ (Gen5.Flag.E 6))
    (hspan : Submodule.span ℝ (Set.range fun i => Gen5.Flag.tl (((Bz T).map (Int.cast : ℤ → ℝ)) i)) = K)
    (bl : Ball) (hbl : bl ∈ T.balls) :
    ∃ x : Gen5.Flag.E 6, x ∈ K ∧ 0 ≤ (bl.r : ℝ) / 2 ^ 30 ∧
      (∀ j : Fin 6, (bl.r : ℝ) / 2 ^ 30 *
        ‖K.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ Gen5.Flag.dZ (x j) - 1 / (6 : ℕ)) ∧
      ∀ y : Fin 6 → ℤ, ⟪Gen5.Flag.emb y, x⟫ = ((VN 5 bl.t ⬝ᵥ (Bz T *ᵥ y) : ℤ) : ℝ) / 2 ^ 40 := by
  have hN := node_facts T hT
  have hb := (core_parts T hT).1 bl hbl
  simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hb
  obtain ⟨⟨⟨hr0, hlt⟩, _⟩, hj⟩ := hb
  rw [hN.lb] at hlt
  have hcol : ∀ j : Fin 6, dot bl.t (col T.b j) = ∑ i, VN 5 bl.t i * Bz T i j := by
    intro j
    rw [dot_VN (n := 5) _ _ (by simp [col, hN.lb]), col_toM T.b hN.lb]; rfl
  refine Gen5.Flag.ball_point_n (Bz T) K hspan T.D hN.Dpos hN.det (VN 5 bl.t) bl.r hr0 6 (by norm_num)
    (fun j => ?_)
  obtain ⟨h1, h2⟩ := hj j j.2
  rw [hcol] at h1 h2
  rw [hN.wn j, ← hN.adj] at h2
  refine ⟨by exact_mod_cast h1, ?_⟩
  push_cast
  exact h2

theorem gcd_dvd_CL (c : Fin 5 → ℤ) (i : Fin 5) : (gcdL (CL c) : ℤ) ∣ c i := by
  have h : gcdL (CL c) = Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd 0 (c 0).natAbs) (c 1).natAbs) (c 2).natAbs)
      (c 3).natAbs) (c 4).natAbs := by simp [gcdL, CL]
  rw [h, Int.natCast_dvd]
  fin_cases i
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
  · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

theorem adj_sym (T : TNode) (hN : NodeFacts T) (i j : ℕ) : ent T.adj i j = ent T.adj j i := by
  have hS : (Am T)ᵀ = Am T := by
    rw [← hN.adj, adjugate_transpose, transpose_mul, transpose_transpose]
  by_cases hi : i < 5 <;> by_cases hj : j < 5
  · have := congrFun (congrFun hS ⟨i, hi⟩) ⟨j, hj⟩
    simp only [transpose_apply, Am, Gen5.LM.toM] at this
    exact this.symm
  all_goals
    have hrow : ∀ k, k < 5 → ∀ l, 5 ≤ l → ent T.adj k l = 0 := by
      intro k hk l hl
      have hk' : k < T.adj.length := by rw [hN.la]; exact hk
      have hl' : (T.adj.getD k []).length = 5 := by
        apply hN.lar; simp [List.getD_eq_getElem?_getD, hk']
      simp only [ent]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hcol : ∀ k, 5 ≤ k → ∀ l, ent T.adj k l = 0 := by
      intro k hk l
      simp only [ent]; rw [List.getD_eq_getElem?_getD (l := T.adj), List.getElem?_eq_none (by rw [hN.la]; omega)]
      simp
  · rw [hrow i hi j (by omega), hcol j (by omega) i]
  · rw [hcol i (by omega) j, hrow j hj i (by omega)]
  · rw [hcol i (by omega) j, hcol j (by omega) i]

theorem uS_bound (T : Int) : Gen5.dist T P40 ≤ 1024 * (uS T : Int) := by
  have h0 : 0 ≤ dist T 1099511627776 := (two_dist_le T 1099511627776 (by norm_num)).1
  show dist T 1099511627776 ≤ 1024 * ((((dist T 1099511627776).toNat + 1023) / 1024 : ℕ) : ℤ)
  omega

theorem tailC_three : Gen5.Flag.tailC 3 = 37 / 9 := by
  norm_num [Gen5.Flag.tailC, Finset.sum_range_succ]

/-- **the depth-1 keep and box clauses** for a flag through an accepted node. -/
theorem top_keep (T : TNode) (hT : nodeCore T = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 T.h1)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t)) :
    keepF T.b [] T.fast ((CL (Bz T *ᵥ hs 1)).map pn) = true ∧
      ∀ i : Fin 5, |(Bz T *ᵥ hs 1) i| ≤ (T.box.getD i 0 : ℤ) := by
  have hN := node_facts T hT
  have LF := top_lfacts T hT hs h0
  have hspan := LF.span v hF
  obtain ⟨hballs, hrpos, hbox, hfast⟩ := core_parts T hT
  have hNL' : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / (6 : ℕ) ≤ Gen5.Flag.dZ ((v j : ℝ) * t) := by
    simpa using hNL
  set c := Bz T *ᵥ hs 1
  set N := Gen5.Flag.qN (Bz T) (Am T) (hs 1)
  have hNq : Gen6.quadL T.adj (CL c) = N := by
    have := quadL_eq (m := 5) T.adj hN.la hN.lar (CL c) rfl
    rw [VN_CL] at this; exact this
  have hab : dot (CL c) (matVec T.adj (matVec T.b T.e)) = c ⬝ᵥ (Am T *ᵥ (Bz T *ᵥ VN 6 T.e)) := by
    rw [dot_VN (n := 5) _ _ (by simp [matVec, hN.la]), VN_CL, ← mulVec_toM (k := 5) T.adj hN.la _ (by simp [matVec, hN.lb]),
      mulVec_toM T.b hN.lb T.e hN.le]
  -- the largest ball
  obtain ⟨bl0, hbl0, hr0⟩ : ∃ bl ∈ T.balls, rmaxOf T.balls = bl.r := by
    rcases rmax_mem T.balls 0 with h | h
    · exfalso; rw [rmaxOf] at hrpos; omega
    · exact h
  obtain ⟨x0, hx0, hρ0, hball0, -⟩ := top_ball T hT _ hspan bl0 hbl0
  obtain ⟨hell, hboxc⟩ := LF.top_ell_box v hv hF _ hNL' bl0.r x0 hx0 hρ0 hball0
  rw [← hr0] at hell hboxc
  refine ⟨?_, fun i => ?_⟩
  · rw [← hfast]
    apply keepF_mkNF lvlTop T.adj _ T.D 1 (rmaxOf T.balls) T.balls T.b [] (CL c)
      (by simp [CL, matVec, hN.la]) (by simp [matVec]) (adj_sym T hN) hN.Dpos (by norm_num)
      (by norm_num [lvlTop]) (by norm_num [lvlTop]) (by norm_num [lvlTop]) (by norm_num [lvlTop])
    · intro bl hbl y hy
      have := hballs bl hbl
      simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
      exact this.1.2 y hy
    · rw [hNq]; norm_num [lvlTop, Gen5.P60, P60] at hell ⊢; linarith
    · rw [hNq]; have := LF.kz v hF; linarith
    · set g := gcdL (CL c)
      have hw : c = (g : ℤ) • fun i => c i / g := by
        funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (Int.mul_ediv_cancel' (gcd_dvd_CL c i)).symm
      have := LF.prim v hF (Gen5.LM.toM T.X 6 5) hN.rinv g _ hw
      have := Int.eq_one_of_dvd_one (by positivity) this
      exact_mod_cast this
    · rw [hNq, hab]; have := LF.rplus v hF; simpa using this
    · rfl
    · intro bl hbl
      obtain ⟨x, hx, hρ, hball, hsx⟩ := top_ball T hT _ hspan bl hbl
      have hl : bl.t.length = 5 := by
        have := hballs bl hbl
        simp only [ballOK, Bool.and_eq_true, beq_iff_eq] at this
        rw [this.1.1.2, hN.lb]
      have hdt : dot (CL c) bl.t = VN 5 bl.t ⬝ᵥ c := by
        rw [dot_VN (n := 5) _ _ hl, VN_CL, dotProduct_comm]
      have hS := LF.sball (by norm_num) v hv hF _ hNL' bl.r x hx hρ hball (VN 5 bl.t ⬝ᵥ c) (hsx (hs 1))
        (uS (VN 5 bl.t ⬝ᵥ c)) (uS_bound _) 37 27 (by norm_num) (by rw [tailC_three]; norm_num)
      rw [hNq, hdt]; norm_num [lvlTop, Gen5.P60, P60] at hS ⊢; linarith
  · have hb := hbox
    simp only [box1OK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, forceI_eq,
      decide_eq_true_eq] at hb
    have hbi := hb.2 i i.2
    have hG : ((gram T.b).getD i []).getD i 0 = (Bz T * (Bz T)ᵀ) i i := by
      rw [← gram_toM T.b hN.lb hN.lr]; rfl
    rw [hG] at hbi
    have := hboxc i _ (by positivity) hbi
    have ec : c i = (Bz T *ᵥ hs 1) i := rfl
    rw [abs_lt] at this; rw [abs_le]; constructor <;> omega

theorem normT_or_neg (c : Fin 5 → ℤ) (hc : c ≠ 0) :
    Gen6.LB.normT (CL c) ∨ Gen6.LB.normT (CL ((-1 : ℤ) • c)) := by
  have h : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0) := by
    rintro ⟨h0, h1, h2, h3, h4⟩; apply hc; funext i; fin_cases i <;> assumption
  simp only [CL, Gen6.LB.normT, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  omega

/-- a normalised class of the box passing `keepF` is a listed child of the node -/
theorem child_listed (T : TNode) (hT : nodeCore T = true) (hS : survOK T = true) (c : Fin 5 → ℤ)
    (hn : Gen6.LB.normT (CL c)) (hbx : ∀ i : Fin 5, |c i| ≤ (T.box.getD i 0 : ℤ))
    (hk : keepF T.b [] T.fast ((CL c).map pn) = true) :
    ∃ ch ∈ T.children, ch.c = CL c := by
  have hN := node_facts T hT
  obtain ⟨hballs, -, hbox, hfast⟩ := core_parts T hT
  have hFS : Gen6.LB.FShape T.b [] T.fast 4 := by
    rw [← hfast]
    refine Gen6.LB.fshape_mkNF _ _ _ _ _ _ _ _ _ 4 (by simp [matVec, hN.la]) ?_ hN.Dpos hN.lb (by simp)
    intro bl hbl
    have := hballs bl hbl
    simp only [ballOK, Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1.1.2, hN.lb]
  have hbl5 : T.box.length = 5 := by
    simp only [box1OK, Bool.and_eq_true, beq_iff_eq] at hbox; exact hbox.1
  obtain ⟨B0, Bs, hB⟩ : ∃ B0 Bs, T.box = B0 :: Bs := by
    cases h : T.box with
    | nil => rw [h] at hbl5; simp at hbl5
    | cons a l => exact ⟨a, l, rfl⟩
  have hBs : Bs.length = 4 := by rw [hB] at hbl5; simpa using hbl5
  have hb0 : |c 0| ≤ (B0 : ℤ) := by have := hbx 0; rwa [hB] at this
  have hbt : ∀ i, i < 4 → (([c 1, c 2, c 3, c 4] : List Int).getD i 0).natAbs ≤ Bs.getD i 0 := by
    intro i hi
    have key : ∀ j : Fin 5, (j : ℕ) = i + 1 → (c j).natAbs ≤ Bs.getD i 0 := by
      intro j hj
      have h2 := hbx j
      rw [hB] at h2
      have e : (B0 :: Bs).getD j 0 = Bs.getD i 0 := by rw [hj]; rfl
      rw [e] at h2
      rw [← Int.ofNat_le, Int.natCast_natAbs]; exact h2
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact key 1 rfl
    · exact key 2 rfl
    · exact key 3 rfl
    · exact key 4 rfl
  -- membership in the slice of x = pn (c 0)
  have hc0 : 0 ≤ c 0 := by
    simp only [CL, Gen6.LB.normT] at hn; omega
  have hpn0 : pn (c 0) = ((c 0).toNat, 0) := by
    simp only [pn, pos, neg]; ext <;> simp <;> omega
  have hmemS : CL c ∈ survSlice T (pn (c 0)) := by
    rw [hpn0]
    simp only [survSlice, lt_irrefl, if_false, hB, List.tail_cons]
    have hkey : keepF T.b [] T.fast ([((c 0).toNat, 0)] ++ [c 1, c 2, c 3, c 4].map Gen6.LB.pp) = true := by
      have e : (CL c).map pn = [((c 0).toNat, 0)] ++ [c 1, c 2, c 3, c 4].map Gen6.LB.pp := by
        simp only [CL, List.map_cons, List.map_nil, List.singleton_append, ← hpn0]; rfl
      rw [← e]; exact hk
    split_ifs with hz
    · have hz0 : c 0 = 0 := by have := Int.toNat_eq_zero.1 hz; omega
      have hn' : Gen6.LB.normT [c 1, c 2, c 3, c 4] := by
        rcases hn with h | ⟨_, h⟩
        · omega
        · exact h
      have := Gen6.LB.normRest_complete T.b [] T.fast 4 hFS [c 1, c 2, c 3, c 4] [(0, 0)] Bs hn'
        (by simp [hBs]) rfl hbt (by rw [show ((0 : ℕ), (0 : ℕ)) = ((c 0).toNat, 0) by simp [hz0]]; exact hkey)
      simpa [CL, hz0, toI] using this
    · have := Gen6.LB.fullRest_complete T.b [] T.fast 4 hFS [c 1, c 2, c 3, c 4] [((c 0).toNat, 0)] Bs
        (by simp) (by simp [hBs]) rfl hbt hkey
      have ht : toI ((c 0).toNat, 0) = c 0 := by
        simp only [toI, Int.subNatNat_eq_coe, Nat.cast_zero, sub_zero]; exact Int.toNat_of_nonneg hc0
      simpa [CL, ht] using this
  -- the slice is the group of x
  simp only [survOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hS
  obtain ⟨hlen, hz⟩ := hS
  rw [hB, List.headD_cons] at hlen hz
  set k := B0 + (c 0).toNat
  have hk : k < 2 * B0 + 1 := by have := abs_le.1 hb0; omega
  have hlg : T.groups.length = 2 * B0 + 1 := by rw [hlen]; simp [rangeZ]
  have hmem : (pn (c 0), T.groups[k]'(by omega)) ∈ (rangeZP B0).zip T.groups := by
    rw [List.mem_iff_getElem]
    refine ⟨k, by simp [rangeZP, hlg]; omega, ?_⟩
    simp [rangeZP, hpn0]
    omega
  have hsl := hz _ hmem
  simp only [sliceOK, beq_iff_eq] at hsl
  rw [hsl] at hmemS
  obtain ⟨ch, hch, hcc⟩ := List.mem_map.1 hmemS
  exact ⟨ch, List.mem_flatten.2 ⟨_, List.getElem_mem _, hch⟩, hcc⟩

theorem rechoose_eval6 (hs : ℕ → Fin 6 → ℤ) (s a : ℤ) :
    (fun i => if i = 1 then s • hs 1 + a • hs 0 else hs i) 0 = hs 0 ∧
    (fun i => if i = 1 then s • hs 1 + a • hs 0 else hs i) 1 = s • hs 1 + a • hs 0 := by simp

/-- **`HTopNode`**: a flag through an accepted depth-1 node, for a non-lonely vector, reaches a listed rep. -/
theorem top_node_gen (repH : List (List Int × List Int)) (T : TNode) (hC : nodeCore T = true)
    (hK : ∀ ch ∈ T.children, childOK1 repH T.h1 T.b ch = true)
    (hlist : ∀ c : Fin 5 → ℤ, Gen6.LB.normT (CL c) → (∀ i : Fin 5, |c i| ≤ (T.box.getD i 0 : ℤ)) →
      keepF T.b [] T.fast ((CL c).map pn) = true → 0 < quadL T.adj (CL c) → ∃ ch ∈ T.children, ch.c = CL c)
    (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 T.h1)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t)) :
    ∃ p ∈ repH, ∃ g : Gen5.Flag.SP 6, ∃ hs' : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g.act v) hs' ∧
      hs' 0 = VN 6 p.1 ∧ hs' 1 = VN 6 p.2 := by
  have hN := node_facts T hC
  have LF := top_lfacts T hC hs h0
  have hc0 : Bz T *ᵥ hs 1 ≠ 0 := by
    intro h
    have := LF.Npos v hF
    simp only [Gen5.Flag.qN] at this
    rw [show (0 + 1 : ℕ) = 1 from rfl, h] at this
    simp at this
  obtain ⟨ε, hε, hnorm⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ Gen6.LB.normT (CL (ε • (Bz T *ᵥ hs 1))) := by
    rcases normT_or_neg _ hc0 with h | h
    · exact ⟨1, rfl, by simpa using h⟩
    · exact ⟨-1, rfl, h⟩
  set hsE : ℕ → Fin 6 → ℤ := fun i => if i = 1 then ε • hs 1 + (0 : ℤ) • hs 0 else hs i
  have hFE : Gen5.Flag.IsFlag v hsE := Gen5.Flag.flag_rechoose v hs hF (by norm_num) ε 0 hε
  obtain ⟨hE0, hE1⟩ := rechoose_eval6 hs ε 0
  have hE0' : hsE 0 = VN 6 T.h1 := hE0.trans h0
  have hcE : Bz T *ᵥ hsE 1 = ε • (Bz T *ᵥ hs 1) := by
    show Bz T *ᵥ (ε • hs 1 + (0 : ℤ) • hs 0) = _
    rw [zero_smul, add_zero, mulVec_smul]
  rw [← hcE] at hnorm
  obtain ⟨hk, hbx⟩ := top_keep T hC v hv hsE hFE hE0' hNL
  have hposE : 0 < quadL T.adj (CL (Bz T *ᵥ hsE 1)) := by
    have := quadL_eq (m := 5) T.adj hN.la hN.lar (CL (Bz T *ᵥ hsE 1)) rfl
    rw [VN_CL] at this; rw [this]; exact (top_lfacts T hC hsE hE0').Npos v hFE
  obtain ⟨ch, hch, hcc⟩ := hlist _ hnorm hbx hk hposE
  have hok := hK ch hch
  simp only [childOK1, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hl2, hmv⟩, hperm⟩, heps⟩, hwit⟩ := hok
  cases hr : repH[ch.ri]? with
  | none => rw [hr] at hwit; simp at hwit
  | some p =>
    rw [hr] at hwit
    simp only [Bool.and_eq_true, beq_iff_eq] at hwit
    obtain ⟨hw1, hw2⟩ := hwit
    have hpmem : p ∈ repH := List.mem_of_getElem? hr
    have hB2 : Bz T *ᵥ VN 6 ch.h2 = Bz T *ᵥ hsE 1 := by
      rw [mulVec_toM T.b hN.lb ch.h2 hl2, hmv, hcc, VN_CL]
    have hspanE := (top_lfacts T hC hsE hE0').span v hFE
    obtain ⟨z, hz⟩ := h2_shift T hN hsE hspanE hE0' (VN 6 ch.h2) hB2
    set g := spOf ch.perm ch.sg hperm
    have hFG := Gen5.Flag.flag_act g v hsE hFE
    have hG0 : g.act (hsE 0) = VN 6 p.1 := by rw [hE0', spOf_act, hw1]
    have hG1 : g.act (hsE 1) = ch.eps • VN 6 p.2 + (ch.a + z) • VN 6 p.1 := by
      rw [hz, Gen5.Flag.SP.act_add, Gen5.Flag.SP.act_smul, spOf_act, hw2, VN_lin, hG0, add_smul]; abel
    set hsG : ℕ → Fin 6 → ℤ := fun i => g.act (hsE i)
    have hFR := Gen5.Flag.flag_rechoose (g.act v) hsG hFG (by norm_num) ch.eps (-(ch.eps * (ch.a + z))) heps
    refine ⟨p, hpmem, g, _, hFR, ?_, ?_⟩
    · simp only [if_neg (show (0 : ℕ) ≠ 1 by norm_num)]; exact hG0
    · simp only [if_pos rfl]
      show ch.eps • g.act (hsE 1) + -(ch.eps * (ch.a + z)) • g.act (hsE 0) = VN 6 p.2
      rw [hG1, hG0, smul_add, smul_smul, smul_smul, heps, one_smul, neg_smul, mul_smul]
      abel

theorem top_node_rep (repH : List (List Int × List Int)) (T : TNode) (hT : nodeOK repH T = true)
    (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 T.h1)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t)) :
    ∃ p ∈ repH, ∃ g : Gen5.Flag.SP 6, ∃ hs' : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g.act v) hs' ∧
      hs' 0 = VN 6 p.1 ∧ hs' 1 = VN 6 p.2 := by
  simp only [nodeOK, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨⟨hC, hS⟩, hK⟩ := hT
  exact top_node_gen repH T hC hK (fun c hn hbx hk _ => child_listed T hC hS c hn hbx hk) v hv hs hF h0 hNL

end Gen6.Top

#print axioms Gen6.Top.top_keep
#print axioms Gen6.Top.child_listed
#print axioms Gen6.Top.top_node_rep
#print axioms Gen6.Top.top_node_gen
