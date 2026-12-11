import LRSpectrumFull.Sext6.Gen6.LaneB.HKid6
import LRSpectrumFull.Sext6.Gen6.LaneA.MkNFVal
import LRSpectrumFull.Sext6.Gen6.LaneA.Rep6Enum
import LRSpectrumFull.Sext6.Gen6.FableP.Level3
import LRSpectrumFull.Sext6.Gen5.FlagNeg

/-!
# Lane B, n = 6: lane A's `HRepStep` (2026-12-10)

Rep level `k = 1`, `d = 4` via lane A's `rep_lfacts`. For a non-lonely flag through a checked rep:
U-normalise (`u_wlog_gen6`, `d = 4`), sign-normalise (`flag_neg` at 2), prove the integer clauses of the class
`c4 R hs` (ellipsoid 111/27, R, R+, gcd, (S) 7/9, box), feed lane A's `keepF_mkNF`, then `rep_listed`.
-/

namespace Gen6.LB

open Gen6 Gen6L Gen6.Top Matrix RealInnerProductSpace

/-- the ball point at the rep, for a ball passing `ballOK` -/
theorem rep_ball_point6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2)
    (bl : Ball) (hb : ballOK R.b R.D R.wn bl = true) :
    ∃ x : Gen5.Flag.E 6, x ∈ (Gen5.Flag.Lsp hs 2)ᗮ ∧ 0 ≤ (bl.r : ℝ) / 2 ^ 30 ∧
      (∀ j : Fin 6, (bl.r : ℝ) / 2 ^ 30 *
        ‖(Gen5.Flag.Lsp hs 2)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))‖ ≤ Gen5.Flag.dZ (x j) - 1 / 6) ∧
      ⟪Gen5.Flag.emb (hs 2), x⟫ = ((dot (c4 R hs) bl.t : ℤ) : ℝ) / 2 ^ 40 := by
  have F := rep_lfacts R hR hs h0 h1
  obtain ⟨lb, lbr, la, lar, -, hwn⟩ := rep_lists R hR
  set Bz := Gen5.LM.toM R.b 4 6
  simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    forceI_eq] at hb
  obtain ⟨⟨⟨hr0, hlt⟩, _⟩, hj⟩ := hb
  rw [lb] at hlt
  obtain ⟨x, hx, hρ, hball, hin⟩ := Gen5.Flag.ball_point_n Bz _ (F.span v hF) R.D F.Dpos F.det (VN 4 bl.t) bl.r hr0
    6 (by norm_num) (fun j => by
      obtain ⟨ha, hle⟩ := hj j j.2
      have hd : ∑ i, VN 4 bl.t i * Bz i j = dot bl.t (col R.b j) := by
        rw [dot_VN (n := 4) _ _ (by rw [col_length, lb]), col_VN4 R lb]; rfl
      have hw : (fun i => Bz i j) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ fun i => Bz i j) = R.wn.getD j 0 := by
        rw [F.adj, hwn]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some,
          Option.getD_some]
        rw [quadL_eq6 R.adj la lar _ (by rw [col_length, lb]), col_VN4 R lb]
      rw [hd, hw]
      exact ⟨ha, le_of_eq_of_le (by norm_num; left; left; rfl) hle⟩)
  refine ⟨x, hx, hρ, hball, ?_⟩
  rw [hin (hs 2), dot_VN (n := 4) (c4 R hs) bl.t hlt, VN_c4, dotProduct_comm]

theorem rep_gcd6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2) :
    gcdL (c4 R hs) = 1 := by
  have F := rep_lfacts R hR hs h0 h1
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have hX : rightInvOK R.b R.X 4 = true := by tauto
  set U := Gen5.LM.toM R.b 4 6
  set Xm : Matrix (Fin 6) (Fin 4) ℤ := fun k j => (R.X.getD k []).getD j 0
  have hUX : U * Xm = 1 := by
    simp only [rightInvOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hX
    obtain ⟨⟨hl, -⟩, hij⟩ := hX
    ext i j
    have h := hij i i.2 j j.2
    rw [mul_apply, one_apply]
    have e : ∑ k : Fin 6, U i k * Xm k j = dot (R.b.getD i []) (R.X.map fun row => row.getD (j : Nat) 0) := by
      rw [dot_sum' _ _ (m := 6) (by simp [hl])]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : Nat) < R.X.length := by rw [hl]; exact k.2
      simp [U, Gen5.LM.toM, Xm, List.getD, hk]
    rw [e, h]
    by_cases hij' : i = j
    · subst hij'; simp
    · have : (i : Nat) ≠ j := fun h => hij' (Fin.ext h)
      simp [hij', this]
  set c := U *ᵥ hs (1 + 1)
  set g0 : ℕ := Nat.gcd (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs) (c 3).natAbs
  set g : Int := (g0 : Int)
  have hd : ∀ i : Fin 4, g ∣ c i := by
    intro i
    apply Int.natCast_dvd.2
    fin_cases i
    · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    · exact (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have hdiv := F.prim v hF Xm hUX g (fun i => c i / g) (by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (Int.mul_ediv_cancel' (hd i)).symm)
  have : (g : Int) = 1 ∨ g = -1 := Int.isUnit_iff.1 (isUnit_of_dvd_one hdiv)
  have hg : g0 = 1 := by
    rcases this with h | h
    · simp only [g] at h; exact_mod_cast h
    · exfalso; have : (0 : Int) ≤ g := by positivity
      omega
  have e4 : c4 R hs = [c 0, c 1, c 2, c 3] := rfl
  rw [e4]
  simpa [gcdL] using hg

/-- the integer clauses of the rep class -/
theorem rep_int6 (R : Rep6) (hT : repTopOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t)) :
    0 < quadL R.adj (c4 R hs) ∧
    4 * 27 * rmaxOf R.balls * rmaxOf R.balls * quadL R.adj (c4 R hs) < 111 * R.D * P60 ∧
    3 * R.D * R.D ≤ 4 * R.Dm * quadL R.adj (c4 R hs) ∧
    R.D * R.D ≤ quadL R.adj (c4 R hs) * R.Dm +
      dist (dot (c4 R hs) R.ab) R.D * dist (dot (c4 R hs) R.ab) R.D ∧
    (∀ bl ∈ R.balls, ∀ u : ℤ, dist (dot (c4 R hs) bl.t) P40 ≤ 1024 * u →
      9 * (bl.r * bl.r) * quadL R.adj (c4 R hs) < 7 * R.D * P60 + 9 * R.D * (u * u)) ∧
    (∀ i : Fin 4, ((Gen5.LM.toM R.b 4 6 *ᵥ hs 2) i).natAbs ≤ R.B.getD i 0) := by
  have hT' := hT
  simp only [repTopOK, Bool.and_eq_true, forceI_eq, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hT'
  have hR : repDataOK R = true := hT'.1.1.1
  have hballs : ∀ bl ∈ R.balls, ballOK R.b R.D R.wn bl = true := hT'.1.1.2
  have hrpos : 0 < rmaxOf R.balls := hT'.1.2
  have hbox : boxOK lvlRep R.g R.B (rmaxOf R.balls) = true := hT'.2.1
  have F := rep_lfacts R hR hs h0 h1
  obtain ⟨lb, lbr, la, lar, hg, -⟩ := rep_lists R hR
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have hab : R.ab = matVec R.adj (matVec R.b R.e) := by tauto
  have hle : R.e.length = 6 := by tauto
  set Bz := Gen5.LM.toM R.b 4 6
  set A := Gen5.LM.toM R.adj 4 4
  have hN : Gen5.Flag.qN Bz A (hs (1 + 1)) = quadL R.adj (c4 R hs) := by
    rw [quadL_eq6 R.adj la lar _ (c4_length R hs), VN_c4]
  have hNpos := F.Npos v hF
  rw [hN] at hNpos
  obtain ⟨blm, hblm, hblr⟩ : ∃ bl ∈ R.balls, rmaxOf R.balls = bl.r := by
    rcases rmax_mem6 R.balls 0 with h | h
    · exfalso; rw [rmaxOf] at hrpos; omega
    · exact h
  have hell : 4 * 27 * rmaxOf R.balls * rmaxOf R.balls * quadL R.adj (c4 R hs) < 111 * R.D * P60 := by
    obtain ⟨x, hx, hρ, hball, -⟩ := rep_ball_point6 R hR v hs hF h0 h1 blm (hballs blm hblm)
    have := F.ell v hv hF (1 / 6) hNL blm.r x hx hρ hball 111 27 (by norm_num)
      (by norm_num [Gen5.Flag.tailC, Finset.sum_range_succ])
    rw [hN] at this
    rw [hblr]; exact this
  have hkz := F.kz v hF
  rw [hN] at hkz
  have hrp := F.rplus v hF
  rw [hN] at hrp
  have hdotab : (Bz *ᵥ hs (1 + 1)) ⬝ᵥ (A *ᵥ (Bz *ᵥ VN 6 R.e)) = dot (c4 R hs) R.ab := by
    rw [hab, dot_VN (n := 4) _ _ (by simp [matVec, la]), ← mulVec_toM (k := 4) R.adj la (matVec R.b R.e) (by simp [matVec, lb]),
      ← mulVec_toM R.b lb _ hle, VN_c4]
  rw [hdotab] at hrp
  have hS : ∀ bl ∈ R.balls, ∀ u : ℤ, dist (dot (c4 R hs) bl.t) P40 ≤ 1024 * u →
      9 * (bl.r * bl.r) * quadL R.adj (c4 R hs) < 7 * R.D * P60 + 9 * R.D * (u * u) := by
    intro bl hbl u hu
    obtain ⟨x, hx, hρ, hball, hin⟩ := rep_ball_point6 R hR v hs hF h0 h1 bl (hballs bl hbl)
    have := F.sball (by norm_num) v hv hF (1 / 6) hNL bl.r x hx hρ hball _ hin u hu 7 9 (by norm_num)
      (by norm_num [Gen5.Flag.tailC, Finset.sum_range_succ])
    rw [hN] at this
    exact this
  have hboxc : ∀ i : Fin 4, ((Bz *ᵥ hs 2) i).natAbs ≤ R.B.getD i 0 := by
    intro i
    simp only [boxOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, forceI_eq,
      decide_eq_true_eq] at hbox
    obtain ⟨hBl, hbB⟩ := hbox
    have hgl : R.g.length = 4 := by rw [hg]; simp [gram, lb]
    have hb := hbB i (by rw [hBl, hgl]; exact i.2)
    have hGi : (R.g.getD i []).getD i 0 = (Bz * Bzᵀ) i i := by
      rw [hg, ← gram_toM R.b lb lbr]; rfl
    rw [hGi] at hb
    have hB1 : (0 : ℤ) < (R.B.getD i 0 : ℕ) + 1 := by omega
    have hell' : 4 * 27 * rmaxOf R.balls * rmaxOf R.balls * Gen5.Flag.qN Bz A (hs (1 + 1)) < 111 * R.D * P60 := by
      rw [hN]; exact hell
    have := F.ell_box v hF (rmaxOf R.balls) 111 27 (by norm_num) (by norm_num) hell' i _ hB1
      (by simpa [lvlRep] using hb)
    have h2 := abs_lt.1 this
    have : (((Bz *ᵥ hs 2) i).natAbs : ℤ) = |(Bz *ᵥ hs (1 + 1)) i| := Int.natCast_natAbs _
    omega
  exact ⟨hNpos, hell, hkz, by simpa [Gen5.dist, dist] using hrp, hS, hboxc⟩

theorem adj_sym6 (R : Rep6) (hR : repDataOK R = true) (i j : ℕ) :
    Fast.ent R.adj i j = Fast.ent R.adj j i := by
  have F := rep_lfacts R hR (fun i => if i = 0 then VN 6 R.h1 else VN 6 R.h2) rfl rfl
  obtain ⟨lb, lbr, la, lar, -, -⟩ := rep_lists R hR
  have hsymM : (Gen5.LM.toM R.adj 4 4)ᵀ = Gen5.LM.toM R.adj 4 4 := by
    rw [← F.adj, adjugate_transpose, transpose_mul, transpose_transpose]
  have hrow : ∀ i : ℕ, i < 4 → (R.adj.getD i []).length = 4 := fun i hi => by
    apply lar; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have hout : ∀ i j : ℕ, 4 ≤ i → Fast.ent R.adj i j = 0 := fun i j hi => by
    simp [Fast.ent, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : R.adj.length ≤ i)]
  have hout2 : ∀ i j : ℕ, i < 4 → 4 ≤ j → Fast.ent R.adj i j = 0 := fun i j hi hj => by
    have := hrow i hi
    simp only [Fast.ent]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  by_cases hi : i < 4
  · by_cases hj : j < 4
    · have := congrFun (congrFun hsymM ⟨j, hj⟩) ⟨i, hi⟩
      simpa [Gen5.LM.toM, Fast.ent] using this
    · rw [hout2 i j hi (by omega), hout j i (by omega)]
  · by_cases hj : j < 4
    · rw [hout i j (by omega), hout2 j i hj (by omega)]
    · rw [hout i j (by omega), hout j i (by omega)]

/-- **the rep class passes `keepF`** -/
theorem rep_keepF6 (R : Rep6) (hT : repTopOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = VN 6 R.h1) (h1 : hs 1 = VN 6 R.h2)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (hU : uKeep R.b R.J (c4 R hs) = true) :
    keepF R.b R.J R.fast ((c4 R hs).map Fast.pn) = true := by
  have hT' := hT
  simp only [repTopOK, Bool.and_eq_true, forceI_eq, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hT'
  have hR : repDataOK R = true := hT'.1.1.1
  have hballs : ∀ bl ∈ R.balls, ballOK R.b R.D R.wn bl = true := hT'.1.1.2
  have hfast : mkNF lvlRep R.adj R.ab R.D R.Dm (rmaxOf R.balls) R.balls R.b R.J = R.fast := hT'.2.2
  obtain ⟨hN, hell, hkz, hrp, hS, -⟩ := rep_int6 R hT v hv hs hF h0 h1 hNL
  obtain ⟨lb, lbr, la, lar, -, -⟩ := rep_lists R hR
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have hab : R.ab = matVec R.adj (matVec R.b R.e) := by tauto
  have hDm : 0 < R.Dm := by tauto
  have hD : 0 < R.D := by tauto
  have habl : R.ab.length = 4 := by rw [hab]; simp [matVec, la]
  rw [← hfast]
  refine Fast.keepF_mkNF lvlRep R.adj R.ab R.D R.Dm _ R.balls R.b R.J (c4 R hs) (by rw [habl]; rfl)
    (by rw [habl, la]) (adj_sym6 R hR) hD hDm (by decide) (by decide) (by decide) (by decide) ?_
    (by simpa [lvlRep] using hell) hkz (rep_gcd6 R hR v hs hF h0 h1) hrp hU ?_
  · intro bl hbl y hy
    have hbo := hballs bl hbl
    simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbo
    exact hbo.1.2 y hy
  · intro bl hbl
    set u := Fast.uS (dot (c4 R hs) bl.t) with hu
    have hd0 : 0 ≤ dist (dot (c4 R hs) bl.t) P40 := (Gen5.two_dist_le _ _ (by norm_num [P40])).1
    have hu' : dist (dot (c4 R hs) bl.t) P40 ≤ 1024 * (u : ℤ) := by
      simp only [hu, Fast.uS]
      have e : (1099511627776 : ℤ) = P40 := by norm_num [P40]
      rw [e]
      have := Int.toNat_of_nonneg hd0
      omega
    simpa [lvlRep] using hS bl hbl u hu'

theorem normT_or_neg (a b c d : ℤ) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    normT [a, b, c, d] ∨ normT [-a, -b, -c, -d] := by
  simp only [normT]; omega

theorem jok_rep6 (R : Rep6) (hR : repDataOK R = true) : JOKg6 4 R.b R.J := by
  simp only [repDataOK, adjOKL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR
  have hJ : ∀ p ∈ R.J, (p.1 < 6 ∧ vecMat p.2 R.b = unitVec 6 p.1) ∧ p.2.length = 4 := hR.1.1.2
  have hn : (R.J.map Prod.fst).Nodup := hR.1.2
  exact ⟨fun p hp => ⟨(hJ p hp).1.2, (hJ p hp).2, (hJ p hp).1.1⟩, hn⟩

theorem dot_rep0 : ∀ (k : ℕ) (m : List Int), dot (List.replicate k 0) m = 0
  | 0, m => by cases m <;> rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: m => by simp [List.replicate_succ, dot, dot_rep0 k m]

theorem act_ne_zero6 (g : Gen5.Flag.SP 6) (w : Fin 6 → ℤ) (hw : w ≠ 0) : g.act w ≠ 0 := by
  intro h; apply hw; funext j
  have := natAbs_act6 g w (g.σ.symm j)
  rw [h, Equiv.apply_symm_apply] at this
  simpa using this.symm

/-- **lane A's `HRepStep`** -/
theorem hRepStep6 : Gen6.Cov.HRepStep := by
  intro R cs kids hc w hw hs hF h0 h1 hNL
  have hT : repTopOK R = true := by
    simp only [checkRep6, Bool.and_eq_true] at hc; tauto
  have hR : repDataOK R = true := repDataOK_of_checkRep6 R cs kids hc
  obtain ⟨lb, lbr, -, -, -, -⟩ := rep_lists R hR
  have F := rep_lfacts R hR hs h0 h1
  have hJ := jok_rep6 R hR
  -- U-normalisation
  obtain ⟨g, hfix, hU⟩ := u_wlog_gen6 (d := 4) (by norm_num) R.b lb lbr R.J hJ (hs 2)
  set hs1 : ℕ → Fin 6 → ℤ := fun i => g.act (hs i) with hhs1
  have hF1 : Gen5.Flag.IsFlag (g.act w) hs1 := Gen5.Flag.flag_act g w hs hF
  have hfx : ∀ k, k < 2 → hs1 k = hs k := fun k hk =>
    hfix _ (fix_of_cls_zero (by norm_num) _ lb lbr R.J hJ _ (F.perp k hk))
  have h01 : hs1 0 = VN 6 R.h1 := by rw [hfx 0 (by norm_num), h0]
  have h11 : hs1 1 = VN 6 R.h2 := by rw [hfx 1 (by norm_num), h1]
  have hU1 : uKeep R.b R.J (c4 R hs1) = true := by
    have e : cls6 R.b 4 (g.act (hs 2)) = c4 R hs1 := by
      simp only [cls6, List.ofFn_succ, List.ofFn_zero]; rfl
    rw [← e]; exact hU
  have hw1 := act_ne_zero6 g w hw
  have hL : ¬ Lonely6 w := fun h => hNL ((lonely6_iff_dZ w).1 h)
  have hNL1 := not_lonely6_dZ (nl_act6 g w hL)
  have hT' := hT
  simp only [repTopOK, Bool.and_eq_true, forceI_eq, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hT'
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have hBl : R.B.length = 4 := by tauto
  obtain ⟨B0, B1, B2, B3, hB⟩ : ∃ B0 B1 B2 B3, R.B = [B0, B1, B2, B3] := by
    match h : R.B, hBl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have hS := rep_fshape R hT
  -- conclusion for a U-normal flag
  have fin : ∀ hs2 : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g.act w) hs2 → hs2 0 = VN 6 R.h1 → hs2 1 = VN 6 R.h2 →
      uKeep R.b R.J (c4 R hs2) = true → normT (c4 R hs2) →
      ∃ x, x < R.B.headD 0 + 1 ∧ c4 R hs2 ∈ Gen6.survSlice R (x, 0) := by
    intro hs2 hF2 h02 h12 hU2 hn
    obtain ⟨-, -, -, -, -, hbox⟩ := rep_int6 R hT (g.act w) hw1 hs2 hF2 h02 h12 hNL1
    have hk := rep_keepF6 R hT (g.act w) hw1 hs2 hF2 h02 h12 hNL1 hU2
    have b0 := hbox 0; have b1 := hbox 1; have b2 := hbox 2; have b3 := hbox 3
    rw [hB] at b0 b1 b2 b3
    obtain ⟨x, hx, hm⟩ := rep_listed R hS B0 B1 B2 B3 hB _ _ _ _ hn b0 b1 b2 b3 hk
    exact ⟨x, by rw [hB]; exact hx, hm⟩
  -- nonzero class
  obtain ⟨hN, -⟩ := rep_int6 R hT (g.act w) hw1 hs1 hF1 h01 h11 hNL1
  have hnz : ¬ ((Gen5.LM.toM R.b 4 6 *ᵥ hs1 2) 0 = 0 ∧ (Gen5.LM.toM R.b 4 6 *ᵥ hs1 2) 1 = 0 ∧
      (Gen5.LM.toM R.b 4 6 *ᵥ hs1 2) 2 = 0 ∧ (Gen5.LM.toM R.b 4 6 *ᵥ hs1 2) 3 = 0) := by
    rintro ⟨a, b, c, d⟩
    have e : c4 R hs1 = [0, 0, 0, 0] := by simp only [c4]; rw [show Gen6.LM R.b 4 6 = Gen5.LM.toM R.b 4 6 from rfl, a, b, c, d]
    rw [e] at hN
    have : quadL R.adj [0, 0, 0, 0] = 0 := dot_rep0 4 _
    omega
  rcases normT_or_neg _ _ _ _ hnz with hn | hn
  · exact ⟨g, hs1, hF1, h01, h11, fin hs1 hF1 h01 h11 hU1 hn⟩
  · set hs2 : ℕ → Fin 6 → ℤ := fun i => if i = 2 then -hs1 2 else hs1 i
    have hF2 : Gen5.Flag.IsFlag (g.act w) hs2 := Gen5.Flag.flag_neg _ hs1 hF1 2
    have h02 : hs2 0 = VN 6 R.h1 := by simp [hs2, h01]
    have h12 : hs2 1 = VN 6 R.h2 := by simp [hs2, h11]
    have e : c4 R hs2 = (c4 R hs1).map Neg.neg := by simp [c4, hs2, mulVec_neg]
    have hU2 : uKeep R.b R.J (c4 R hs2) = true := by rw [e, uKeep_neg6]; exact hU1
    have hn2 : normT (c4 R hs2) := by
      rw [e]; simpa [c4, show Gen6.LM R.b 4 6 = Gen5.LM.toM R.b 4 6 from rfl] using hn
    exact ⟨g, hs2, hF2, h02, h12, fin hs2 hF2 h02 h12 hU2 hn2⟩

end Gen6.LB

#print axioms Gen6.LB.hRepStep6
#print axioms Gen6.LB.rep_keepF6
#print axioms Gen6.LB.rep_int6
#print axioms Gen6.LB.rep_gcd6
