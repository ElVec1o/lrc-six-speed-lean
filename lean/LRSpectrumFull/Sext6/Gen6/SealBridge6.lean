import LRSpectrumFull.Sext6.Gen6.SealedF
import LRSpectrumFull.Sext6.Gen6.FableP.Sealed
import LRSpectrumFull.Sext6.Gen6.FastC6Eq

/-! # Gen6 lane C (2026-12-10): the fast-path seals give the interface `Checked6` -/

namespace Gen6

theorem RepDone_of_F {extra : Child6 → Bool} {p : List Int × List Int} (h : RepDoneF extra p) : RepDone extra p := by
  obtain ⟨R, cs, kids, hc, hx, h1, h2⟩ := h
  exact ⟨R, cs, kids, by rw [← FastC.checkRep6F_eq]; exact hc, hx, h1, h2⟩

theorem checked6_of_F {extra : Child6 → Bool} (h : Checked6F extra) : Checked6 extra := by
  obtain ⟨repH, fs, h1, h2, h3⟩ := h
  exact ⟨repH, fs, h1, h2, fun p hp => RepDone_of_F (h3 p hp)⟩

end Gen6
