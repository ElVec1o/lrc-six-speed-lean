import LRSpectrumFull.Sext6.Gen6.LaneB.RepStep6
import LRSpectrumFull.Sext6.Gen6.LaneB.HKid6

/-!
# Gen6: the six-speed classification from the checked certificate (data-free)   (2026-12-10, lane A)

`gen6_final : Checked6 kidExtra6 → ∀ v, Adm6 v → (¬ Lonely6 v ↔ Exc6 v)`.
Composition: lane A `gen6_of_checked'` (top tree, `HTopNode`, RepLink via `RepDone`), lane B `hRepStep6`, `hKid6`.
-/

namespace Gen6

theorem gen6_final (hC : Checked6 kidExtra6) (v : Fin 6 → ℤ) (hv : Adm6 v) :
    ¬ Gen6L.Lonely6 v ↔ Gen6L.Exc6 v :=
  Gen6.Cov.gen6_of_checked' hC Gen6.LB.hRepStep6 Gen6.LB.hKid6 v hv

end Gen6

#print axioms Gen6.gen6_final
