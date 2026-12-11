import LRSpectrumFull.Sext6.Gen6.Check6
import LRSpectrumFull.Sext6.Gen6.LaneB.CritData6

/-!
# Lane B, n = 6: extra per-shard checks, core Lean only (no Mathlib)   (2026-12-10)

Decided per shard in the final run (`RepDone kidExtra6`). `kidExtra6` checks, for every child of a depth-3 node:
* leaf: polygon vertex indices `L.pp` in range, leaf `J` coordinates `< 6` and distinct;
* crit: the child's rows `M · P.b` are the `bp` of a row of lane C's `crit6` export (the CritLink).
-/

namespace Gen6

def jokL6 (J : List (Nat × List Int)) : Bool :=
  J.all (fun p => decide (p.1 < 6)) && decide (J.map Prod.fst).Nodup

def leafExtra6 (L : Leaf) : Bool :=
  L.pp.length == 4 && L.pp.all (fun i => decide (i < L.poly.length)) && jokL6 L.J

def critExtra6 (P : Node3) (M : List (List Int)) : Bool :=
  Gen6L.CritData.crit6.any fun r => r.bp == M.map (fun row => vecMat row P.b)

def child3Extra6 (P : Node3) (ch : Child3) : Bool :=
  match ch.k with
  | .leaf L => leafExtra6 L
  | .crit M => critExtra6 P M
  | _ => true

def kidExtra6 (ch : Child6) : Bool :=
  match ch.k with
  | .node P => P.children.all (child3Extra6 P)
  | _ => true

end Gen6
