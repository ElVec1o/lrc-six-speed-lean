import LRSpectrumFull.Sext6.Gen6.LaneA.Cover6
import LRSpectrumFull.Sext6.Gen6.LaneB.RepKid6

/-! # Lane B (2026-12-10): lane A's `HKid kidExtra6` is a theorem -/

namespace Gen6.LB

open Gen6 Gen6L

theorem repDataOK_of_checkRep6 (R : Rep6) (cs : List (List Int)) (kids : List Child6)
    (h : checkRep6 R cs kids = true) : repDataOK R = true := by
  simp only [checkRep6, repTopOK, Bool.and_eq_true] at h
  tauto

theorem hKid6 : Gen6.Cov.HKid kidExtra6 := by
  intro R cs kids hc ch _ hX hok v hs hF h0 h1 hcls
  exact kid_sound6 R (repDataOK_of_checkRep6 R cs kids hc) ch hX hok v hs hF h0 h1 hcls

end Gen6.LB

#print axioms Gen6.LB.hKid6
