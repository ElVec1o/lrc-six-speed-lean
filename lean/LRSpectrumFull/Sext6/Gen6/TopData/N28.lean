import LRSpectrumFull.Sext6.Gen6.TopData.N28s0

namespace Gen6.Top

set_option Elab.async false

theorem node28_ok : fateOK repH (.node node28) = true := by
  refine fateOK_node repH _ node28_core ?_ ?_
  · rw [survOK, show node28.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node28g3, node28g4, node28g5, node28g6] from rfl, show node28.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node28_s0, node28_s1, node28_s2, node28_s3, node28_s4, node28_s5, node28_s6]
    decide
  · rw [show node28.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node28g3, node28g4, node28g5, node28g6].flatten from rfl, show node28.h1 = [3, 2, 1, 1, 1, 0] from rfl, show node28.b = [[0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [1, -1, -1, 0, 0, 0], [0, 1, 0, -1, -1, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node28g3_ok, node28g4_ok, node28g5_ok, node28g6_ok]

end Gen6.Top
