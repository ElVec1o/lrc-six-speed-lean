import LRSpectrumFull.Sext6.Gen6.TopData.N14s0

namespace Gen6.Top

set_option Elab.async false

theorem node14_ok : fateOK repH (.node node14) = true := by
  refine fateOK_node repH _ node14_core ?_ ?_
  · rw [survOK, show node14.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node14g4, node14g5, node14g6, node14g7, node14g8] from rfl, show node14.box.headD 0 = 4 from rfl,
      show rangeZP 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node14_s0, node14_s1, node14_s2, node14_s3, node14_s4, node14_s5, node14_s6, node14_s7, node14_s8]
    decide
  · rw [show node14.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node14g4, node14g5, node14g6, node14g7, node14g8].flatten from rfl, show node14.h1 = [2, 2, 2, 1, 0, 0] from rfl, show node14.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, -2, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node14g4_ok, node14g5_ok, node14g6_ok, node14g7_ok, node14g8_ok]

end Gen6.Top
