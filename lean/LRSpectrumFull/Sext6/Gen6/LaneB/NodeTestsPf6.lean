import LRSpectrumFull.Sext6.Gen6.LaneB.NodeSound6
import LRSpectrumFull.Sext6.Gen6.LaneB.NodeKeep6
import LRSpectrumFull.Sext6.Gen5.FlagNeg

/-! # Lane B (2026-12-10): `NodeTests6` is a theorem (node instance of `LFacts` + lane A's `keepF_of`) -/

namespace Gen6.LB

open Gen6 Gen6L Matrix

theorem nodeTests6 (R : Rep6) (hR : repDataOK R = true) (P : Node3) (N4 : Int) : NodeTests6 R P N4 := by
  intro v hs hv hF h0 h1 hP hL hU
  have hNL := not_lonely6_dZ hL
  -- the flipped flag
  set hsn : ℕ → Fin 6 → ℤ := fun i => if i = 3 then -hs 3 else hs i with hhsn
  have hFn : Gen5.Flag.IsFlag v hsn := Gen5.Flag.flag_neg v hs hF 3
  have hfixn : ∀ k, k < 3 → hsn k = hs k := fun k hk => by simp [hsn, show k ≠ 3 by omega]
  have hn3 : hsn 3 = -hs 3 := by simp [hsn]
  have h0n : hsn 0 = LV R.h1 6 := by rw [hfixn 0 (by norm_num), h0]
  have h1n : hsn 1 = LV R.h2 6 := by rw [hfixn 1 (by norm_num), h1]
  have hPn : node3DataOK R (c4 R hsn) N4 P = true := by
    simp only [c4, hfixn 2 (by norm_num)]; exact hP
  have hUn : uKeep P.b P.J (c3 P hsn) = true := by
    have e : c3 P hsn = (c3 P hs).map Neg.neg := by simp [c3, hn3, mulVec_neg]
    rw [e, uKeep_neg6]; exact hU
  -- generic conclusion for a flag
  have gen : ∀ hs' : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag v hs' → hs' 0 = LV R.h1 6 → hs' 1 = LV R.h2 6 →
      node3DataOK R (c4 R hs') N4 P = true → uKeep P.b P.J (c3 P hs') = true →
      ((LM P.b 3 6 *ᵥ hs' 3) 0 = 0 ∧ (LM P.b 3 6 *ᵥ hs' 3) 1 = 0 ∧ (LM P.b 3 6 *ᵥ hs' 3) 2 = 0 → False) ∧
      (∀ i : Fin 3, ((LM P.b 3 6 *ᵥ hs' 3) i).natAbs ≤ P.B.getD i 0) ∧
      keepF P.b P.J P.fast [pp ((LM P.b 3 6 *ᵥ hs' 3) 0), pp ((LM P.b 3 6 *ᵥ hs' 3) 1),
        pp ((LM P.b 3 6 *ᵥ hs' 3) 2)] = true := by
    intro hs' hF' h0' h1' hP' hU'
    obtain ⟨hN, -, -, -, -, hbox⟩ := node_int6 R hR v hv hs' hF' h0' h1' N4 P hP' hNL
    refine ⟨fun ⟨a, b, c⟩ => ?_, hbox, node_keepF6 R hR v hv hs' hF' h0' h1' N4 P hP' hNL hU'⟩
    simp only [cl3, a, b, c] at hN
    simp [quad, matVec, dot, List.range_succ] at hN
  by_cases hnm : 0 < (LM P.b 3 6 *ᵥ hs 3) 0 ∨ ((LM P.b 3 6 *ᵥ hs 3) 0 = 0 ∧ 0 < (LM P.b 3 6 *ᵥ hs 3) 1) ∨
      ((LM P.b 3 6 *ᵥ hs 3) 0 = 0 ∧ (LM P.b 3 6 *ᵥ hs 3) 1 = 0 ∧ 0 < (LM P.b 3 6 *ᵥ hs 3) 2)
  · obtain ⟨-, hbox, hk⟩ := gen hs hF h0 h1 hP hU
    exact ⟨hs, hF, fun _ _ => rfl, _, _, _, rfl, hnm, hbox 0, hbox 1, hbox 2, hk⟩
  · obtain ⟨hz, hbox, hk⟩ := gen hsn hFn h0n h1n hPn hUn
    have hz' := (gen hs hF h0 h1 hP hU).1
    refine ⟨hsn, hFn, hfixn, _, _, _, rfl, ?_, hbox 0, hbox 1, hbox 2, hk⟩
    simp only [hn3, mulVec_neg, Pi.neg_apply]
    generalize (LM P.b 3 6 *ᵥ hs 3) 0 = a at hnm hz' ⊢
    generalize (LM P.b 3 6 *ᵥ hs 3) 1 = b at hnm hz' ⊢
    generalize (LM P.b 3 6 *ᵥ hs 3) 2 = c at hnm hz' ⊢
    have hz'' : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := hz'
    omega

/-- **node soundness**, with `NodeTests6` discharged; only `CritLink6` remains. -/
theorem node_sound6' (R : Rep6) (hR : repDataOK R = true) (ch : Child6) (P : Node3)
    (hc : child6OK R ch = true) (hk : ch.k = .node P) (hX : kidExtra6 ch = true) (hCL : CritLink6 P)
    (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs)
    (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6) (hcls : c4 R hs = ch.c) :
    Exc6 v ∨ Lonely6 v ∨ ¬ Adm6 v :=
  node_sound6 R hR ch P hc hk hX (nodeTests6 R hR P _) hCL v hs hF h0 h1 hcls

theorem critLink6_of_extra (ch : Child6) (P : Node3) (hk : ch.k = .node P) (hX : kidExtra6 ch = true) :
    CritLink6 P := fun _ hc M hM => kidExtra6_crit hX hk hc hM

/-- **node soundness from checker acceptance alone** (`repDataOK`, `child6OK`, `kidExtra6`). -/
theorem node_sound6'' (R : Rep6) (hR : repDataOK R = true) (ch : Child6) (P : Node3)
    (hc : child6OK R ch = true) (hk : ch.k = .node P) (hX : kidExtra6 ch = true)
    (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ) (hF : Gen5.Flag.IsFlag v hs)
    (h0 : hs 0 = LV R.h1 6) (h1 : hs 1 = LV R.h2 6) (hcls : c4 R hs = ch.c) :
    Exc6 v ∨ Lonely6 v ∨ ¬ Adm6 v :=
  node_sound6' R hR ch P hc hk hX (critLink6_of_extra ch P hk hX) v hs hF h0 h1 hcls

end Gen6.LB

#print axioms Gen6.LB.node_sound6''
#print axioms Gen6.LB.nodeTests6
#print axioms Gen6.LB.node_sound6'
