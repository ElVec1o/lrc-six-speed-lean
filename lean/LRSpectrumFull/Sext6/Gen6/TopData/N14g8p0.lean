import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node14g8p0 : List TChild := [
    { c := [4, 0, -1, -1, 1], h2 := [0, 1, 0, 0, 4, 0], ri := 3093, perm := [0, 1, 2, 3, 5, 4], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 0 },
    { c := [4, 0, 0, 1, 0], h2 := [1, 0, 0, 0, 4, 0], ri := 3093, perm := [1, 0, 2, 3, 5, 4], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 0 },
    { c := [4, 0, 1, 0, 0], h2 := [0, 0, 1, 0, 4, 0], ri := 3093, perm := [0, 2, 1, 3, 5, 4], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 0 }]

theorem node14g8p0_ok : node14g8p0.all (childOK1 repH [2, 2, 2, 1, 0, 0] [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]]) = true := by decide +kernel

end Gen6.Top
