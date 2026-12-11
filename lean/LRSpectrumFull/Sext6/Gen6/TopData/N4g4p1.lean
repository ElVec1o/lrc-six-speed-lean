import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node4g4p1 : List TChild := [
    { c := [0, 4, 2, 1, 2], h2 := [0, 0, 4, 2, 1, 2], ri := 660, perm := [3, 5, 4, 2, 0, 1], sg := [1, 1, 1, 1, 1, 1], eps := -1, a := 2 },
    { c := [0, 4, 2, 2, 1], h2 := [0, 0, 4, 2, 2, 1], ri := 660, perm := [3, 4, 5, 2, 1, 0], sg := [1, 1, 1, 1, 1, 1], eps := -1, a := 2 }]

theorem node4g4p1_ok : node4g4p1.all (childOK1 repH [1, 1, 1, 1, 1, 1] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [-1, 0, 0, 0, 0, 1]]) = true := by decide +kernel

end Gen6.Top
