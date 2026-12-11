import LRSpectrumFull.Sext6.Gen6.TopData.N13s0

namespace Gen6.Top

set_option Elab.async false

theorem node13_ok : fateOK repH (.node node13) = true := by
  refine fateOK_node repH _ node13_core ?_ ?_
  · rw [survOK, show node13.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node13g5, node13g6, node13g7, node13g8, node13g9, ([] : List TChild)] from rfl, show node13.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node13_s0, node13_s1, node13_s2, node13_s3, node13_s4, node13_s5, node13_s6, node13_s7, node13_s8, node13_s9, node13_s10]
    decide
  · rw [show node13.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node13g5, node13g6, node13g7, node13g8, node13g9, ([] : List TChild)].flatten from rfl, show node13.h1 = [2, 2, 1, 1, 1, 1] from rfl, show node13.b = [[1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 0, -1, 0, 0, 1], [0, 1, 0, -1, -1, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node13g5_ok, node13g6_ok, node13g7_ok, node13g8_ok, node13g9_ok]

end Gen6.Top
