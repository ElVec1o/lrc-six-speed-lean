import LRSpectrumFull.Sext6.Gen6.TopData.N2s0

namespace Gen6.Top

set_option Elab.async false

theorem node2_ok : fateOK repH (.node node2) = true := by
  refine fateOK_node repH _ node2_core ?_ ?_
  · rw [survOK, show node2.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node2g5, node2g6, node2g7, node2g8, node2g9, node2g10] from rfl, show node2.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node2_s0, node2_s1, node2_s2, node2_s3, node2_s4, node2_s5, node2_s6, node2_s7, node2_s8, node2_s9, node2_s10]
    decide
  · rw [show node2.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node2g5, node2g6, node2g7, node2g8, node2g9, node2g10].flatten from rfl, show node2.h1 = [1, 1, 1, 1, 0, 0] from rfl, show node2.b = [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node2g5_ok, node2g6_ok, node2g7_ok, node2g8_ok, node2g9_ok, node2g10_ok]

end Gen6.Top
