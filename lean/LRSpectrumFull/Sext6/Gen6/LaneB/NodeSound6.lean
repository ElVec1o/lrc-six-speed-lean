import LRSpectrumFull.Sext6.Gen6.LaneB.NodeShape6
import LRSpectrumFull.Sext6.Gen6.LaneB.NormU6
import LRSpectrumFull.Sext6.Gen6.LaneB.Conv6
import LRSpectrumFull.Sext6.Gen6.LaneB.DeadNode6
import LRSpectrumFull.Sext6.Gen6.LaneB.Nadm6
import LRSpectrumFull.Sext6.Gen6.LaneB.CritRow6

/-!
# Lane B, n = 6: node-level soundness `node_sound6`   (2026-12-10)

From `child6OK R ch = true` with `ch.k = .node P`, every flag through the node gives `Exc6 v ∨ Lonely6 v ∨ ¬ Adm6 v`.
This composes surv3_complete'', the node fates (dead_node6, nadm_node6, crit_plane6 + crit_export_sound, and
leaf_norm6 + leaf_fateU6 + leaf_exc6) and the U normal form node_norm6.

Two named hypotheses are still open:
* `NodeTests6 R P N4`: the node-level integer tests. A non-lonely flag class passing U has a sign-normalised
  representative in the box `P.B` that passes `keepF`. This is the n=6 depth-3 analogue of Gen5 node_balls/node_box,
  composed with lane A's keepF_of.
* `CritLink6 P`: every crit child of `P` appears in lane C's crit6 export (`r.bp = M.map (vecMat · P.b)`).
-/

namespace Gen6.LB

open Gen6 Gen6L Gen6L.CritData Matrix

def c3 (P : Node3) (hs : ℕ → Fin 6 → ℤ) : List Int :=
  [(LM P.b 3 6 *ᵥ hs 3) 0, (LM P.b 3 6 *ᵥ hs 3) 1, (LM P.b 3 6 *ᵥ hs 3) 2]

def c4 (R : Rep6) (hs : ℕ → Fin 6 → ℤ) : List Int :=
  [(LM R.b 4 6 *ᵥ hs 2) 0, (LM R.b 4 6 *ᵥ hs 2) 1, (LM R.b 4 6 *ᵥ hs 2) 2, (LM R.b 4 6 *ᵥ hs 2) 3]

/-- OPEN (node-level integer tests). -/
def NodeTests6 (R : Rep6) (P : Node3) (N4 : Int) : Prop :=
  ∀ (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ), v ≠ 0 → Gen5.Flag.IsFlag v hs → hs 0 = LV R.h1 6 → hs 1 = LV R.h2 6 →
    node3DataOK R (c4 R hs) N4 P = true → ¬ Lonely6 v → uKeep P.b P.J (c3 P hs) = true →
    ∃ hs' : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag v hs' ∧ (∀ k, k < 3 → hs' k = hs k) ∧
      ∃ x y z : Int, c3 P hs' = [x, y, z] ∧ (0 < x ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y = 0 ∧ 0 < z)) ∧
        x.natAbs ≤ P.B.getD 0 0 ∧ y.natAbs ≤ P.B.getD 1 0 ∧ z.natAbs ≤ P.B.getD 2 0 ∧
        keepF P.b P.J P.fast [pp x, pp y, pp z] = true

/-- OPEN (crit link to lane C's export). -/
def CritLink6 (P : Node3) : Prop :=
  ∀ ch3 ∈ P.children, ∀ M, ch3.k = .crit M → ∃ r ∈ crit6, r.bp = M.map (fun row => vecMat row P.b)

theorem natAbs_act6 (g : Gen5.Flag.SP 6) (v : Fin 6 → ℤ) (i : Fin 6) :
    (g.act v i).natAbs = (v (g.σ i)).natAbs := by
  simp only [Gen5.Flag.SP.act, Int.natAbs_mul]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 (g.hs i) with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

theorem adm_act6 (g : Gen5.Flag.SP 6) (v : Fin 6 → ℤ) (h : Adm6 v) : Adm6 (g.act v) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · intro h0
    have := natAbs_act6 g v i
    rw [h0] at this
    exact h.1 _ (Int.natAbs_eq_zero.1 this.symm)
  · rw [natAbs_act6, natAbs_act6]
    exact h.2 _ _ (fun e => hij (g.σ.injective e))

theorem nl_act6 (g : Gen5.Flag.SP 6) (v : Fin 6 → ℤ) (h : ¬ Lonely6 v) : ¬ Lonely6 (g.act v) := by
  rw [lonely6_iff_dZ, Gen5.Flag.lonely_act, ← lonely6_iff_dZ]; exact h

theorem excAbs_act6 (g : Gen5.Flag.SP 6) (w v : Fin 6 → ℤ) (h : ExcAbs6 w (g.act v)) : ExcAbs6 w v := by
  obtain ⟨k, hk, τ, hτ⟩ := h
  refine ⟨k, hk, g.σ.symm.trans τ, fun j => ?_⟩
  have := hτ (g.σ.symm j)
  have e : |g.act v (g.σ.symm j)| = |v j| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, natAbs_act6, Equiv.apply_symm_apply]
  rw [e] at this
  simpa using this

theorem exc_act6 (g : Gen5.Flag.SP 6) (v : Fin 6 → ℤ) (h : Exc6 (g.act v)) : Exc6 v := by
  rcases h with ⟨l, hl, hx⟩ | ⟨s, hs, hx | hx⟩ | ⟨A, B, h1, h2, h3, hx⟩
  · exact Or.inl ⟨l, hl, excAbs_act6 g _ _ hx⟩
  · exact Or.inr (Or.inl ⟨s, hs, Or.inl (excAbs_act6 g _ _ hx)⟩)
  · exact Or.inr (Or.inl ⟨s, hs, Or.inr (excAbs_act6 g _ _ hx)⟩)
  · exact Or.inr (Or.inr ⟨A, B, h1, h2, h3, excAbs_act6 g _ _ hx⟩)

/-- **Node-level soundness** (n = 6, depth-3 node). -/
theorem node_sound6 (R : Rep6) (hR : repDataOK R = true) (ch : Child6) (P : Node3)
    (hc : child6OK R ch = true) (hk : ch.k = .node P) (hX : kidExtra6 ch = true)
    (hT : NodeTests6 R P (quadL R.adj ch.c)) (hCL : CritLink6 P)
    (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs)
    (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6) (hcls : c4 R hs = ch.c) :
    Exc6 v ∨ Lonely6 v ∨ ¬ Adm6 v := by
  by_cases hL : Lonely6 v
  · exact Or.inr (Or.inl hL)
  by_cases hA : Adm6 v
  swap
  · exact Or.inr (Or.inr hA)
  left
  have hD : 0 < P.D := (node_raw6 R ch P hc hk).2.2.1
  have hc' := hc
  simp only [child6OK, hk, forceI_eq, Bool.and_eq_true] at hc'
  obtain ⟨-, hn⟩ := hc'
  simp only [node3OK, Bool.and_eq_true] at hn
  obtain ⟨⟨hP, hS⟩, hch⟩ := hn
  generalize hN : quadL R.adj ch.c = N4 at hP hT
  rw [← hcls] at hP
  -- U normal form at the node
  obtain ⟨g, hfix, hU⟩ := node_norm6 R hR hs h0 h1 N4 P hP
  obtain ⟨hs1, hhs1⟩ : ∃ hs1 : ℕ → Fin 6 → ℤ, hs1 = fun i => g.act (hs i) := ⟨_, rfl⟩
  have hF1 : Gen5.Flag.IsFlag (g.act v) hs1 := hhs1 ▸ Gen5.Flag.flag_act g v hs hF
  have hfix1 : ∀ k, k < 3 → hs1 k = hs k := fun k hk => by rw [hhs1]; exact hfix k hk
  have h01 : hs1 0 = LV R.h1 6 := by rw [hfix1 0 (by norm_num), h0]
  have h11 : hs1 1 = LV R.h2 6 := by rw [hfix1 1 (by norm_num), h1]
  have hP1 : node3DataOK R (c4 R hs1) N4 P = true := by
    simp only [c4, hfix1 2 (by norm_num)]; exact hP
  have hU1 : uKeep P.b P.J (c3 P hs1) = true := by rw [hhs1]; exact hU
  have hA1 := adm_act6 g v hA
  have hL1 := nl_act6 g v hL
  have hv1 := adm6_ne_zero hA1
  -- node tests (open hypothesis) and completeness of the line-wise checker
  obtain ⟨hs2, hF2, hfix2, x, y, z, hxyz, hnm, hx, hy, hz, hkeep⟩ := hT (g.act v) hs1 hv1 hF1 h01 h11 hP1 hL1 hU1
  have h02 : hs2 0 = LV R.h1 6 := by rw [hfix2 0 (by norm_num), h01]
  have h12 : hs2 1 = LV R.h2 6 := by rw [hfix2 1 (by norm_num), h11]
  have hP2 : node3DataOK R (c4 R hs2) N4 P = true := by
    simp only [c4, hfix2 2 (by norm_num)]; simpa only [c4] using hP1
  have hmem := surv3_complete'' R ch P hc hk x y z hnm hx hy hz hkeep
  simp only [node3SurvOK, beq_iff_eq] at hS
  rw [hS] at hmem
  obtain ⟨ch3, hch3, hc3⟩ := List.mem_map.1 hmem
  have hok := List.all_eq_true.1 hch ch3 hch3
  simp only [child3OK, forceI_eq, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  rw [hc3, ← hxyz] at hok
  apply exc_act6 g
  cases hkk : ch3.k with
  | dead tau =>
    rw [hkk] at hok
    exact absurd ((lonely6_iff_dZ _).2 (dead_node6 R hR (g.act v) hv1 hs2 hF2 h02 h12 N4 P hP2 tau hok)) hL1
  | nadm M =>
    rw [hkk] at hok
    simp only [Bool.and_eq_true] at hok
    rcases nadm_node6 R hR (g.act v) hs2 hF2 h02 h12 N4 P hP2 M hok.1 hok.2 with ⟨j, hj⟩ | ⟨j, l, hjl, he⟩
    · exact absurd hj (hA1.1 j)
    · exact absurd he (hA1.2 j l hjl)
  | crit M =>
    rw [hkk] at hok
    obtain ⟨r, hr, hbp⟩ := hCL ch3 hch3 M hkk
    obtain ⟨a, ha⟩ := crit_plane6 R hR (g.act v) hs2 hF2 h02 h12 N4 P hP2 M hok
    refine crit_export_sound r hr (g.act v) a (fun j => ?_) hA1.1 hL1
    rw [hbp]; exact ha j
  | leaf L =>
    rw [hkk] at hok
    have hx6 := kidExtra6_leaf hX hk hch3 hkk
    have hpp := (leafExtra6_sound hx6).1
    have hJ := jok_leaf6 P _ _ L hok hx6
    have hM : mOK (rows3 P.g) L.M (c3 P hs2) (quad P.adj (c3 P hs2)) = true := by
      have := hok; simp only [leafOK, Bool.and_eq_true] at this; exact this.1.1.1
    obtain ⟨g2, hfixL, hU2⟩ := leaf_norm6 R hR (g.act v) hs2 hF2 h02 h12 N4 P hP2 L hM hJ
    obtain ⟨hs3, hhs3⟩ : ∃ hs3 : ℕ → Fin 6 → ℤ, hs3 = fun i => g2.act (hs2 i) := ⟨_, rfl⟩
    have hF3 : Gen5.Flag.IsFlag (g2.act (g.act v)) hs3 := hhs3 ▸ Gen5.Flag.flag_act g2 _ hs2 hF2
    have hfix3 : ∀ k, k < 4 → hs3 k = hs2 k := fun k hk => by rw [hhs3]; exact hfixL k hk
    have h03 : hs3 0 = LV R.h1 6 := by rw [hfix3 0 (by norm_num), h02]
    have h13 : hs3 1 = LV R.h2 6 := by rw [hfix3 1 (by norm_num), h12]
    have hP3 : node3DataOK R (c4 R hs3) N4 P = true := by
      simp only [c4, hfix3 2 (by norm_num)]; simpa only [c4] using hP2
    have hL3 : leafOK P (c3 P hs3) (quad P.adj (c3 P hs3)) L = true := by
      simp only [c3, hfix3 3 (by norm_num)]; simpa only [c3] using hok
    have hU3 : uKeep (leafData P.b P.D L).bp L.J
        [(LM (leafData P.b P.D L).bp 2 6 *ᵥ hs3 4) 0, (LM (leafData P.b P.D L).bp 2 6 *ᵥ hs3 4) 1] = true := by
      rw [hhs3]; exact hU2
    have hA3 := adm_act6 g2 _ hA1
    have hL3' := nl_act6 g2 _ hL1
    obtain ⟨c1, c2, hn', e1, e2, hk', lam, hlam, hv'⟩ :=
      leaf_fateU6 R hR (g2.act (g.act v)) (adm6_ne_zero hA3) hs3 hF3 h03 h13 N4 P hP3 L hL3 hpp
        (not_lonely6_dZ hL3') hU3
    exact exc_act6 g2 _ (leaf_exc6 P hD (c3 P hs3) _ L hL3 _ hA3 hL3' c1 c2 hn' e1 e2 hk' lam hlam hv')

end Gen6.LB

#print axioms Gen6.LB.node_sound6
