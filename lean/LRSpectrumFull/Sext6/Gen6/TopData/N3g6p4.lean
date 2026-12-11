import LRSpectrumFull.Sext6.Gen6.TopData.RepH

namespace Gen6.Top

set_option Elab.async false

set_option maxHeartbeats 0 in
noncomputable def node3g6p4 : List TChild := [
    { c := [0, 5, 3, 3, 1], h2 := [0, 0, 5, 3, 3, 1], ri := 610, perm := [3, 4, 2, 0, 1, 5], sg := [1, 1, 1, 1, 1, -1], eps := 1, a := 3 },
    { c := [0, 5, 3, 3, 2], h2 := [0, 0, 5, 3, 3, 2], ri := 612, perm := [3, 4, 2, 0, 1, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 3 },
    { c := [0, 5, 4, 2, 0], h2 := [0, 0, 5, 4, 2, 0], ri := 627, perm := [0, 1, 4, 3, 2, 5], sg := [1, 1, 1, 1, 1, 1], eps := 1, a := 0 }]

theorem node3g6p4_ok : node3g6p4.all (childOK1 repH [1, 1, 1, 1, 1, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by decide +kernel

end Gen6.Top
