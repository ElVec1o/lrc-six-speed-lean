import LRSpectrumFull.Sext6.Gen6.Top6

/-!
# Fable proof seat (2026-12-10): the data-free interface between the kernel run and the soundness proof

`Checked6 extra` says: SOME top tree and SOME rep certificates pass the checkers. It mentions no certificate data,
so the soundness side (`Checked6 extra → classification`, Mathlib) never imports a shard, and the kernel side
(`checked6 : Checked6 extra`, core Lean only) never imports Mathlib. The only module importing both is the final
three-line modus ponens. `extra` = the per-child side checks (lane B `kidExtra6`, crit-row membership), core-only.
-/

namespace Gen6

/-- a rep with header pair `p` is fully certified -/
def RepDone (extra : Child6 → Bool) (p : List Int × List Int) : Prop :=
  ∃ (R : Rep6) (cs : List (List Int)) (kids : List Child6),
    checkRep6 R cs kids = true ∧ kids.all extra = true ∧ R.h1 = p.1 ∧ R.h2 = p.2

def Checked6 (extra : Child6 → Bool) : Prop :=
  ∃ (repH : List (List Int × List Int)) (fs : List Top.Fate),
    fs.map Top.fateH1 = Top.h1Cands ∧ fs.all (Top.fateOK repH) = true ∧ ∀ p ∈ repH, RepDone extra p

/-- per-rep seal (generated: one line per rep, in the rep's assembly module) -/
theorem RepDone.mk' {extra : Child6 → Bool} (R : Rep6) (cs : List (List Int)) (kids : List Child6)
    (h : checkRep6 R cs kids = true) (hx : kids.all extra = true) : RepDone extra (R.h1, R.h2) :=
  ⟨R, cs, kids, h, hx, rfl, rfl⟩

/-- group lemmas (generated: ~50 reps per group module, ~83 groups, one root) -/
theorem done_nil {extra : Child6 → Bool} : ∀ p ∈ ([] : List (List Int × List Int)), RepDone extra p :=
  fun _ h => nomatch h

theorem done_cons {extra : Child6 → Bool} {a : List Int × List Int} {l : List (List Int × List Int)}
    (h : RepDone extra a) (hl : ∀ p ∈ l, RepDone extra p) : ∀ p ∈ a :: l, RepDone extra p := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hl p hp

theorem done_append {extra : Child6 → Bool} {l1 l2 : List (List Int × List Int)}
    (h1 : ∀ p ∈ l1, RepDone extra p) (h2 : ∀ p ∈ l2, RepDone extra p) : ∀ p ∈ l1 ++ l2, RepDone extra p := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

theorem checked6_of {extra : Child6 → Bool} (repH : List (List Int × List Int)) (fs : List Top.Fate)
    (h1 : fs.map Top.fateH1 = Top.h1Cands) (h2 : fs.all (Top.fateOK repH) = true)
    (h3 : ∀ p ∈ repH, RepDone extra p) : Checked6 extra := ⟨repH, fs, h1, h2, h3⟩

end Gen6

#print axioms Gen6.checked6_of
#print axioms Gen6.done_append
