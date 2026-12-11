import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node12g8p0 : List TChild := [
    { c := [4, -1, 0, 0, 0], h2 := [-1, 0, 0, 0, 0, 4], ri := 2914, perm := [0, 1, 2, 3, 4, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 0 },
    { c := [4, 1, 0, 0, -1], h2 := [0, -1, 0, 0, 0, 4], ri := 2914, perm := [1, 0, 2, 3, 4, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 0 }]

theorem node12g8p0_ok : node12g8p0.all (childOK1 repH [2, 2, 1, 1, 1, 0] [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]]) = true := by decide +kernel

end Gen6.Top
