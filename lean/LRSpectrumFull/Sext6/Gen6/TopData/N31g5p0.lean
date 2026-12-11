import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node31g5p0 : List TChild := [
    { c := [2, -3, -1, -1, 2], h2 := [1, 2, 1, 0, 2, -3], ri := 4119, perm := [0, 1, 2, 3, 4, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 0 },
    { c := [2, -3, 1, 1, -2], h2 := [-1, -2, -1, 0, 2, -3], ri := 4119, perm := [0, 1, 2, 3, 4, 5], sg := [1, 1, 1, 1, -1, -1], eps := -1, a := 0 },
    { c := [2, 3, -1, -1, 2], h2 := [1, 2, 1, 0, 2, 3], ri := 4119, perm := [0, 1, 2, 3, 4, 5], sg := [1, 1, 1, 1, 1, -1], eps := 1, a := 0 },
    { c := [2, 3, 1, 1, -2], h2 := [-1, -2, -1, 0, 2, 3], ri := 4119, perm := [0, 1, 2, 3, 4, 5], sg := [1, 1, 1, 1, -1, 1], eps := -1, a := 0 }]

theorem node31g5p0_ok : node31g5p0.all (childOK1 repH [3, 2, 2, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, -1, 0, 0], [-1, 1, 1, -1, 0, 0]]) = true := by decide +kernel

end Gen6.Top
