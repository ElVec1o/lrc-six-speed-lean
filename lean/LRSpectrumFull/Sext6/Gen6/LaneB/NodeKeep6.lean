import LRSpectrumFull.Sext6.Gen6.LaneB.NodeInt6
import LRSpectrumFull.Sext6.Gen6.LaneA.Fast6

/-! # Lane B (2026-12-10): the depth-3 node class passes `keepF` (via lane A's `keepF_of`) -/

namespace Gen6

open Matrix

theorem dot_sum' : ∀ (x y : List Int) {m : ℕ}, y.length = m →
    dot x y = ∑ k : Fin m, x.getD k 0 * y.getD k 0
  | [], y, m, _ => by cases y <;> simp [dot]
  | a :: x, [], m, hy => by subst hy; simp [dot]
  | a :: x, b :: y, m, hy => by
    subst hy
    erw [Fin.sum_univ_succ]
    simp only [dot, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [dot_sum' x y rfl]
    rfl

theorem quadI_node3 (g : List Int) (x0 x1 x2 : Int) (g00 g01 g02 g11 g12 g22 : Int)
    (hg : g = [g00, g01, g02, g01, g11, g12, g02, g12, g22]) :
    Fast.quadI ([x0, x1, x2].map Fast.pn) (mkAdjT (rows3 (adj3 g)) 3) = quad (adj3 g) [x0, x1, x2] := by
  rw [Fast.quadI_mkAdjT, hg]
  simp [Finset.sum_range_succ, Finset.sum_filter, Fast.ent, rows3, adj3, quad, matVec, List.range_succ, dot]
  ring

theorem node_gcd6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true) :
    gcdL (cl3 (LM P.b 3 6 *ᵥ hs 3)) = 1 := by
  have F := node_lfacts6 R hR v hs hF h0 h1 N4 P hP
  have hP' := hP
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, forceI_eq] at hP'
  have hX : rightInvOK P.b P.X 3 = true := by tauto
  set U := LM P.b 3 6
  set Xm : Matrix (Fin 6) (Fin 3) ℤ := fun k j => (P.X.getD k []).getD j 0
  have hUX : U * Xm = 1 := by
    simp only [rightInvOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hX
    obtain ⟨⟨hl, -⟩, hij⟩ := hX
    ext i j
    have h := hij i i.2 j j.2
    rw [mul_apply, one_apply]
    have e : ∑ k : Fin 6, U i k * Xm k j = dot (P.b.getD i []) (P.X.map fun row => row.getD (j : Nat) 0) := by
      rw [dot_sum' _ _ (m := 6) (by simp [hl])]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : Nat) < P.X.length := by rw [hl]; exact k.2
      simp [U, LM, Xm, List.getD, hk]
    rw [e, h]
    by_cases hij' : i = j
    · subst hij'; simp
    · have : (i : Nat) ≠ j := fun h => hij' (Fin.ext h)
      simp [hij', this]
  set c := U *ᵥ hs 3
  set g : Int := (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs : Int)
  have hg0 : g ∣ c 0 := by
    have : (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs) ∣ (c 0).natAbs :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    exact Int.natCast_dvd.2 this
  have hg1 : g ∣ c 1 := by
    have : (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs) ∣ (c 1).natAbs :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.2 this
  have hg2 : g ∣ c 2 := by
    have : (Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs) ∣ (c 2).natAbs := Nat.gcd_dvd_right _ _
    exact Int.natCast_dvd.2 this
  have hdiv := F.prim v hF Xm hUX g ![c 0 / g, c 1 / g, c 2 / g] (by
    ext i
    fin_cases i
    · simp; exact (Int.mul_ediv_cancel' hg0).symm
    · simp; exact (Int.mul_ediv_cancel' hg1).symm
    · simp; exact (Int.mul_ediv_cancel' hg2).symm)
  have : (g : Int) = 1 ∨ g = -1 := Int.isUnit_iff.1 (isUnit_of_dvd_one hdiv)
  have hg : Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs = 1 := by
    rcases this with h | h
    · simp only [g] at h; exact_mod_cast h
    · exfalso; have : (0 : Int) ≤ g := by positivity
      omega
  simpa [gcdL, cl3] using hg

theorem dotI_pn_nat : ∀ (x t : List Int), (∀ a ∈ t, 0 ≤ a) →
    Fast.dotI (x.map Fast.pn) (t.map fun a => (a.toNat, 0)) = dot x t
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: x, b :: t, h => by
    simp only [List.map_cons, Fast.dotI, dot, Fast.pv_pn]
    rw [dotI_pn_nat x t (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    have hb := h b (List.mem_cons_self ..)
    simp [Fast.pv, Int.toNat_of_nonneg hb]

/-- **the node class passes `keepF`** (lane A's `keepF_of` + the LFacts clauses). -/
theorem node_keepF6 (R : Rep6) (hR : repDataOK R = true) (v : Fin 6 → ℤ) (hv : v ≠ 0) (hs : ℕ → Fin 6 → ℤ)
    (hF : Gen5.Flag.IsFlag v hs) (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6)
    (N4 : Int) (P : Node3)
    (hP : node3DataOK R [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2,
      (LM R.b 4 6 *ᵥ hs 2) 3] N4 P = true)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v j : ℝ) * t))
    (hU : uKeep P.b P.J (cl3 (LM P.b 3 6 *ᵥ hs 3)) = true) :
    keepF P.b P.J P.fast ((cl3 (LM P.b 3 6 *ᵥ hs 3)).map Fast.pn) = true := by
  obtain ⟨hN, hell, hkz, hrp, hS, -⟩ := node_int6 R hR v hv hs hF h0 h1 N4 P hP hNL
  have hgcd := node_gcd6 R hR v hs hF h0 h1 N4 P hP
  obtain ⟨b0, b1, b2, hb3, l0, l1, l2, -, -, hgl, hPadj, -, hPD0, -⟩ := node_setup6 R hR hs h0 h1 N4 P hP
  have hR' := hR
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR'
  have hRD : 0 < R.D := by tauto
  have hP' := hP
  simp only [node3DataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, forceI_eq] at hP'
  have hfast : mkNF lvlNode (rows3 P.adj) P.ab P.D R.D (rmaxOf P.balls) P.balls P.b P.J = P.fast := by tauto
  have hballs : ∀ bl ∈ P.balls, ballOK P.b P.D P.wn bl = true := by tauto
  have hab3 : P.ab.length = 3 := by
    have : P.ab = matVec (rows3 P.adj) (matVec P.b P.e) := by tauto
    rw [this]; simp [matVec, rows3]
  set c := LM P.b 3 6 *ᵥ hs 3
  set x := cl3 c
  set N := quad P.adj x
  have hQ : Fast.quadI (x.map Fast.pn) (mkAdjT (rows3 P.adj) 3) = quad P.adj x := by
    have e10 : dot b1 b0 = dot b0 b1 := dot_comm6 _ _
    have e20 : dot b2 b0 = dot b0 b2 := dot_comm6 _ _
    have e21 : dot b2 b1 = dot b1 b2 := dot_comm6 _ _
    rw [hPadj]
    exact quadI_node3 P.g (c 0) (c 1) (c 2) _ _ _ _ _ _ (by rw [hgl, e10, e20, e21])
  rw [← hfast]
  have hD' : 0 < (mkNF lvlNode (rows3 P.adj) P.ab P.D R.D (rmaxOf P.balls) P.balls P.b P.J).D := by
    simp only [mkNF]; omega
  refine Fast.keepF_of _ _ _ _ ?_ hD'
  right
  simp only [mkNF, lvlNode, P60, List.length_map]
  have hpn : (fun x : Int => (pos x, neg x)) = Fast.pn := rfl
  have hNn : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN.le
  have hDn : ((P.D.toNat : ℕ) : ℤ) = P.D := Int.toNat_of_nonneg hPD0.le
  rw [hab3, hQ, hpn, Fast.dotI_pn, hDn]
  refine ⟨?_, ?_, hgcd, ?_, hU, ?_⟩
  · zify [hN.le]
    have a1 : 0 ≤ 4 * 9 * rmaxOf P.balls * rmaxOf P.balls := by
      have := mul_self_nonneg (rmaxOf P.balls); linarith
    have a2 : 0 ≤ 21 * P.D * 1152921504606846976 := by omega
    rw [Int.toNat_of_nonneg a1, Int.toNat_of_nonneg hN.le, Int.toNat_of_nonneg a2]
    have := hell; simp only [P60] at this; linarith
  · zify [hN.le, hRD.le]
    have a3 : 0 ≤ 3 * P.D * P.D := mul_nonneg (by omega) hPD0.le
    rw [Int.toNat_of_nonneg a3, Int.toNat_of_nonneg hRD.le, Int.toNat_of_nonneg hN.le]
    linarith
  · have d0 : 0 ≤ dist (dot x P.ab) P.D := (Gen5.two_dist_le _ _ hPD0).1
    have a4 : 0 ≤ P.D * P.D := mul_nonneg hPD0.le hPD0.le
    zify
    rw [Int.toNat_of_nonneg a4, Int.toNat_of_nonneg hRD.le, Int.toNat_of_nonneg hN.le, Int.toNat_of_nonneg d0]
    linarith
  · intro bl hbl
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hbl
    have hbo := hballs b' hb'
    simp only [ballOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbo
    have ht : ∀ a ∈ b'.t, 0 ≤ a := hbo.1.2
    have hr0 : 0 ≤ b'.r := hbo.1.1.1
    dsimp only
    rw [dotI_pn_nat x b'.t ht]
    set u := Fast.uS (dot x b'.t) with hu
    have hd0 : 0 ≤ dist (dot x b'.t) P40 := (Gen5.two_dist_le _ _ (by norm_num [P40])).1
    have hu' : dist (dot x b'.t) P40 ≤ 1024 * (u : ℤ) := by
      simp only [hu, Fast.uS]
      have e : (1099511627776 : ℤ) = P40 := by norm_num [P40]
      rw [e]
      have := Int.toNat_of_nonneg hd0
      omega
    have key := hS b' hb' u hu'
    have a5 : 0 ≤ 3 * b'.r * b'.r := mul_nonneg (by omega) hr0
    have a6 : 0 ≤ 1 * P.D * 1152921504606846976 := by omega
    have a7 : 0 ≤ 3 * P.D := by omega
    zify
    rw [Int.toNat_of_nonneg a5, Int.toNat_of_nonneg hN.le, Int.toNat_of_nonneg a6, Int.toNat_of_nonneg a7]
    simp only [P60] at key
    push_cast
    linarith

end Gen6

#print axioms Gen6.quadI_node3
#print axioms Gen6.node_keepF6
#print axioms Gen6.node_gcd6
