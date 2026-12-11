import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node23g10p0 : List TChild := [
    { c := [5, 2, 2, 0, -3], h2 := [6, 0, 5, 2, 2, 0], ri := 3846, perm := [0, 3, 4, 1, 2, 5], sg := [1, 1, 1, 1, 1, 1], eps := -1, a := 2 },
    { c := [5, 2, 3, 0, -3], h2 := [7, 0, 5, 2, 3, 0], ri := 3879, perm := [0, 3, 4, 1, 2, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 2 },
    { c := [5, 2, 3, 0, -2], h2 := [8, 0, 5, 2, 3, 0], ri := 3879, perm := [0, 4, 3, 2, 1, 5], sg := [1, 1, 1, 1, 1, 1], eps := -1, a := 3 },
    { c := [5, 3, 2, 0, -3], h2 := [7, 0, 5, 3, 2, 0], ri := 3879, perm := [0, 4, 3, 1, 2, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 2 },
    { c := [5, 3, 2, 0, -2], h2 := [8, 0, 5, 3, 2, 0], ri := 3879, perm := [0, 3, 4, 2, 1, 5], sg := [1, 1, 1, 1, 1, 1], eps := -1, a := 3 },
    { c := [5, 3, 3, 0, -2], h2 := [9, 0, 5, 3, 3, 0], ri := 3846, perm := [0, 3, 4, 2, 1, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 3 }]

theorem node23g10p0_ok : node23g10p0.all (childOK1 repH [3, 1, 1, 1, 1, 0] [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, -1, 0]]) = true := by decide +kernel

end Gen6.Top
