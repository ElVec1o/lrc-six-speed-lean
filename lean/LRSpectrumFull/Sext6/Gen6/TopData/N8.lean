import LRSpectrumFull.Sext6.Gen6.TopData.N8s0

namespace Gen6.Top

set_option Elab.async false

theorem node8_ok : fateOK repH (.node node8) = true := by
  refine fateOK_node repH _ node8_core ?_ ?_
  · rw [survOK, show node8.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node8g5, node8g6, node8g7, node8g8, node8g9, node8g10] from rfl, show node8.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node8_s0, node8_s1, node8_s2, node8_s3, node8_s4, node8_s5, node8_s6, node8_s7, node8_s8, node8_s9, node8_s10]
    decide
  · rw [show node8.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node8g5, node8g6, node8g7, node8g8, node8g9, node8g10].flatten from rfl, show node8.h1 = [2, 1, 1, 1, 1, 0] from rfl, show node8.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node8g5_ok, node8g6_ok, node8g7_ok, node8g8_ok, node8g9_ok, node8g10_ok]

end Gen6.Top
