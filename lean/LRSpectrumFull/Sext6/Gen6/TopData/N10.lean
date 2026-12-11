import LRSpectrumFull.Sext6.Gen6.TopData.N10s0

namespace Gen6.Top

set_option Elab.async false

theorem node10_ok : fateOK repH (.node node10) = true := by
  refine fateOK_node repH _ node10_core ?_ ?_
  · rw [survOK, show node10.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node10g4, node10g5, node10g6, node10g7, node10g8] from rfl, show node10.box.headD 0 = 4 from rfl,
      show rangeZP 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node10_s0, node10_s1, node10_s2, node10_s3, node10_s4, node10_s5, node10_s6, node10_s7, node10_s8]
    decide
  · rw [show node10.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node10g4, node10g5, node10g6, node10g7, node10g8].flatten from rfl, show node10.h1 = [2, 2, 1, 0, 0, 0] from rfl, show node10.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -2, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node10g4_ok, node10g5_ok, node10g6_ok, node10g7_ok, node10g8_ok]

end Gen6.Top
