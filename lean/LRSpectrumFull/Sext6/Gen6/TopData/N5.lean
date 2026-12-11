import LRSpectrumFull.Sext6.Gen6.TopData.N5s0

namespace Gen6.Top

set_option Elab.async false

theorem node5_ok : fateOK repH (.node node5) = true := by
  refine fateOK_node repH _ node5_core ?_ ?_
  · rw [survOK, show node5.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node5g4, node5g5, node5g6, node5g7, node5g8] from rfl, show node5.box.headD 0 = 4 from rfl,
      show rangeZP 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node5_s0, node5_s1, node5_s2, node5_s3, node5_s4, node5_s5, node5_s6, node5_s7, node5_s8]
    decide
  · rw [show node5.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node5g4, node5g5, node5g6, node5g7, node5g8].flatten from rfl, show node5.h1 = [2, 1, 0, 0, 0, 0] from rfl, show node5.b = [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -2, 0, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node5g4_ok, node5g5_ok, node5g6_ok, node5g7_ok, node5g8_ok]

end Gen6.Top
