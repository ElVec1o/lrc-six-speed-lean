import LRSpectrumFull.Sext6.Gen6.TopData.N25s0

namespace Gen6.Top

set_option Elab.async false

theorem node25_ok : fateOK repH (.node node25) = true := by
  refine fateOK_node repH _ node25_core ?_ ?_
  · rw [survOK, show node25.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node25g3, node25g4, node25g5, node25g6] from rfl, show node25.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node25_s0, node25_s1, node25_s2, node25_s3, node25_s4, node25_s5, node25_s6]
    decide
  · rw [show node25.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node25g3, node25g4, node25g5, node25g6].flatten from rfl, show node25.h1 = [3, 2, 0, 0, 0, 0] from rfl, show node25.b = [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [-2, 3, 0, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node25g3_ok, node25g4_ok, node25g5_ok, node25g6_ok]

end Gen6.Top
