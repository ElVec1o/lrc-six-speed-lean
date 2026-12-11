import LRSpectrumFull.Sext6.Gen6.TopData.N23s0

namespace Gen6.Top

set_option Elab.async false

theorem node23_ok : fateOK repH (.node node23) = true := by
  refine fateOK_node repH _ node23_core ?_ ?_
  · rw [survOK, show node23.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node23g5, node23g6, node23g7, node23g8, node23g9, node23g10] from rfl, show node23.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node23_s0, node23_s1, node23_s2, node23_s3, node23_s4, node23_s5, node23_s6, node23_s7, node23_s8, node23_s9, node23_s10]
    decide
  · rw [show node23.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node23g5, node23g6, node23g7, node23g8, node23g9, node23g10].flatten from rfl, show node23.h1 = [3, 1, 1, 1, 1, 0] from rfl, show node23.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, -1, -1, -1, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node23g5_ok, node23g6_ok, node23g7_ok, node23g8_ok, node23g9_ok, node23g10_ok]

end Gen6.Top
