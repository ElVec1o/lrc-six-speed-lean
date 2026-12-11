import LRSpectrumFull.Sext6.Gen6.LaneA.Top6Sound
import LRSpectrumFull.Sext6.Gen6.LaneA.Rep6Enum
import LRSpectrumFull.Sext6.Gen6.FableP.Sealed
import LRSpectrumFull.Sext6.Gen6.LaneB.NodeSound6
import LRSpectrumFull.Sext6.Gen6.LaneA.TopNode6

/-!
# Gen6 lane A: `gen6_of_checked` against the data-free interface `Checked6`   (2026-12-10)

No certificate data is imported. The three remaining analytic steps are named hypotheses (to be discharged,
not assumed in the final theorem):
* `HTopNode`  — depth-1 node clause (LFacts k = 0, d = 5) — lane A, after lane B's `Level.lean`;
* `HRepStep`  — rep clause (LFacts k = 1, d = 4) + `rep_listed`: a flag through a checked rep has a class listed in a slice;
* `HKid`      — child fates (dead / nadm / crit / leaf / node) — lane B (`node_sound6` and siblings).
RepLink: by `RepDone` (Sealed.lean), the header of each `repH` entry is a checked rep — no membership check.
-/

namespace Gen6.Cov

open Gen6 Gen6L Gen6.LB Gen6.Top

def HTopNode (repH : List (List Int × List Int)) : Prop :=
  ∀ T : TNode, nodeOK repH T = true → ∀ v1 : Fin 6 → ℤ, v1 ≠ 0 → ∀ hs : ℕ → Fin 6 → ℤ,
    Gen5.Flag.IsFlag v1 hs → hs 0 = VN 6 T.h1 → (¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((v1 j : ℝ) * t)) →
    ∃ p ∈ repH, ∃ g2 : Gen5.Flag.SP 6, ∃ hs' : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g2.act v1) hs' ∧
      hs' 0 = VN 6 p.1 ∧ hs' 1 = VN 6 p.2

def HRepStep : Prop :=
  ∀ (R : Rep6) (cs : List (List Int)) (kids : List Child6), checkRep6 R cs kids = true →
    ∀ w : Fin 6 → ℤ, w ≠ 0 → ∀ hs : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag w hs → hs 0 = VN 6 R.h1 → hs 1 = VN 6 R.h2 →
    (¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 6 ≤ Gen5.Flag.dZ ((w j : ℝ) * t)) →
    ∃ g3 : Gen5.Flag.SP 6, ∃ hs3 : ℕ → Fin 6 → ℤ, Gen5.Flag.IsFlag (g3.act w) hs3 ∧
      hs3 0 = VN 6 R.h1 ∧ hs3 1 = VN 6 R.h2 ∧
      ∃ x, x < R.B.headD 0 + 1 ∧ c4 R hs3 ∈ Gen6.survSlice R (x, 0)

def HKid (extra : Child6 → Bool) : Prop :=
  ∀ (R : Rep6) (cs : List (List Int)) (kids : List Child6), checkRep6 R cs kids = true →
    ∀ ch ∈ kids, extra ch = true → child6OK R ch = true →
    ∀ (v : Fin 6 → ℤ) (hs : ℕ → Fin 6 → ℤ), Gen5.Flag.IsFlag v hs → hs 0 = VN 6 R.h1 → hs 1 = VN 6 R.h2 →
      c4 R hs = ch.c → Exc6 v ∨ Lonely6 v ∨ ¬ Adm6 v

/-- **n = 6 classification from the checked certificate**, modulo the three named analytic steps. -/
theorem gen6_of_checked {extra : Child6 → Bool} (hC : Checked6 extra)
    (hTop : ∀ repH, HTopNode repH) (hRep : HRepStep) (hKid : HKid extra)
    (v : Fin 6 → ℤ) (hv : Adm6 v) : ¬ Lonely6 v ↔ Exc6 v := by
  refine ⟨fun hl => ?_, exc6_not_lonely v⟩
  obtain ⟨repH, fs, h1, h2, h3⟩ := hC
  obtain ⟨p, hp, g1, g2, hs, hF, e0, e1⟩ :=
    top_sound_of repH fs h1 h2 v hv.1 hv.2 (not_lonely6_dZ hl) (hTop repH)
  obtain ⟨R, cs, kids, hc, hx, eR1, eR2⟩ := h3 p hp
  set w := g2.act (g1.act v)
  have hwA : Adm6 w := adm_act6 _ _ (adm_act6 _ _ hv)
  have hwN : ¬ Lonely6 w := nl_act6 _ _ (nl_act6 _ _ hl)
  obtain ⟨g3, hs3, hF3, h03, h13, x, hxB, hmem⟩ :=
    hRep R cs kids hc w (adm6_ne_zero hwA) hs hF (by rw [e0, ← eR1]) (by rw [e1, ← eR2]) (not_lonely6_dZ hwN)
  obtain ⟨k, hk, hkc, hok⟩ := rep_child R cs kids hc x hxB _ hmem
  have hkx : extra k = true := List.all_eq_true.1 hx k hk
  rcases hKid R cs kids hc k hk hkx hok (g3.act w) hs3 hF3 h03 h13 hkc.symm with hE | hL | hA
  · exact exc_act6 g1 v (exc_act6 g2 _ (exc_act6 g3 w hE))
  · exact absurd hL (nl_act6 _ _ hwN)
  · exact absurd (adm_act6 _ _ hwA) hA

/-- `HTopNode` is discharged (lane A, `TopNode6.top_node_rep`). -/
theorem hTopNode (repH : List (List Int × List Int)) : HTopNode repH :=
  fun T hT v1 hv hs hF h0 hNL => top_node_rep repH T hT v1 hv hs hF h0 hNL

/-- **n = 6 classification from the checked certificate**, modulo `HRepStep` (lane B) and `HKid` (lane B). -/
theorem gen6_of_checked' {extra : Child6 → Bool} (hC : Checked6 extra) (hRep : HRepStep) (hKid : HKid extra)
    (v : Fin 6 → ℤ) (hv : Adm6 v) : ¬ Lonely6 v ↔ Exc6 v :=
  gen6_of_checked hC hTopNode hRep hKid v hv

end Gen6.Cov

#print axioms Gen6.Cov.gen6_of_checked
#print axioms Gen6.Cov.gen6_of_checked'
