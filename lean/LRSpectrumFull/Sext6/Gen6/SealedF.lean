import LRSpectrumFull.Sext6.Gen6.FastC6
import LRSpectrumFull.Sext6.Gen6.Top6

/-!
# Gen6 lane C (2026-12-10): seals on the fast path (core Lean only)

Same shape as `FableP/Sealed.lean` with `checkRep6F` in place of `checkRep6`; `SealBridge6.checked6_of_F` turns
`Checked6F extra` into `Checked6 extra` by `FastC6Eq.checkRep6F_eq`. `RepDoneF0` is the seal without the side
checks, used by pilots until the core-only `kidExtra6` exists.
-/

namespace Gen6
open Gen6.FastC

def RepDoneF0 (p : List Int × List Int) : Prop :=
  ∃ (R : Rep6) (cs : List (List Int)) (kids : List Child6), checkRep6F R cs kids = true ∧ R.h1 = p.1 ∧ R.h2 = p.2

def RepDoneF (extra : Child6 → Bool) (p : List Int × List Int) : Prop :=
  ∃ (R : Rep6) (cs : List (List Int)) (kids : List Child6),
    checkRep6F R cs kids = true ∧ kids.all extra = true ∧ R.h1 = p.1 ∧ R.h2 = p.2

def Checked6F (extra : Child6 → Bool) : Prop :=
  ∃ (repH : List (List Int × List Int)) (fs : List Top.Fate),
    fs.map Top.fateH1 = Top.h1Cands ∧ fs.all (Top.fateOK repH) = true ∧ ∀ p ∈ repH, RepDoneF extra p

theorem RepDoneF0.mk' (R : Rep6) (cs : List (List Int)) (kids : List Child6) (h : checkRep6F R cs kids = true) :
    RepDoneF0 (R.h1, R.h2) := ⟨R, cs, kids, h, rfl, rfl⟩

theorem RepDoneF.mk' {extra : Child6 → Bool} (R : Rep6) (cs : List (List Int)) (kids : List Child6)
    (h : checkRep6F R cs kids = true) (hx : kids.all extra = true) : RepDoneF extra (R.h1, R.h2) :=
  ⟨R, cs, kids, h, hx, rfl, rfl⟩

theorem doneF_nil {P : List Int × List Int → Prop} : ∀ p ∈ ([] : List (List Int × List Int)), P p :=
  fun _ h => nomatch h

theorem doneF_cons {P : List Int × List Int → Prop} {a : List Int × List Int} {l : List (List Int × List Int)}
    (h : P a) (hl : ∀ p ∈ l, P p) : ∀ p ∈ a :: l, P p := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hl p hp

theorem doneF_append {P : List Int × List Int → Prop} {l1 l2 : List (List Int × List Int)}
    (h1 : ∀ p ∈ l1, P p) (h2 : ∀ p ∈ l2, P p) : ∀ p ∈ l1 ++ l2, P p := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

theorem checked6F_of {extra : Child6 → Bool} (repH : List (List Int × List Int)) (fs : List Top.Fate)
    (h1 : fs.map Top.fateH1 = Top.h1Cands) (h2 : fs.all (Top.fateOK repH) = true)
    (h3 : ∀ p ∈ repH, RepDoneF extra p) : Checked6F extra := ⟨repH, fs, h1, h2, h3⟩

end Gen6
