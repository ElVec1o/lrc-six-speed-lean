import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node25g5p1 : List TChild := [
    { c := [2, 2, 2, 1, 1], h2 := [1, 1, 2, 2, 2, 1], ri := 3927, perm := [0, 1, 5, 3, 4, 2], sg := [1, 1, -1, 1, 1, 1], eps := -1, a := 0 },
    { c := [2, 3, 0, 0, -1], h2 := [-1, -1, 2, 3, 0, 0], ri := 3910, perm := [0, 1, 4, 5, 2, 3], sg := [1, 1, 1, 1, 1, -1], eps := 1, a := 0 },
    { c := [2, 3, 0, 0, 0], h2 := [0, 0, 2, 3, 0, 0], ri := 3911, perm := [0, 1, 4, 5, 2, 3], sg := [1, 1, 1, 1, -1, 1], eps := -1, a := 0 },
    { c := [2, 3, 0, 0, 1], h2 := [1, 1, 2, 3, 0, 0], ri := 3910, perm := [0, 1, 4, 5, 2, 3], sg := [1, 1, 1, 1, -1, 1], eps := -1, a := 0 }]

theorem node25g5p1_ok : node25g5p1.all (childOK1 repH [3, 2, 0, 0, 0, 0] [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [-2, 3, 0, 0, 0, 0]]) = true := by decide +kernel

end Gen6.Top
