import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node29g10p0 : List TChild := [
    { c := [5, 2, 2, 3, -2], h2 := [8, 5, 0, 5, 2, 2], ri := 4109, perm := [0, 1, 4, 5, 2, 3], sg := [1, 1, 1, 1, 1, 1], eps := -1, a := 2 },
    { c := [5, 3, 3, 2, -3], h2 := [7, 5, 0, 5, 3, 3], ri := 4109, perm := [0, 1, 4, 5, 3, 2], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 3 }]

theorem node29g10p0_ok : node29g10p0.all (childOK1 repH [3, 2, 1, 1, 1, 1] [[0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 0, -1, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, 0, -1, -1, 0]]) = true := by decide +kernel

end Gen6.Top
