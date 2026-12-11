import LRSpectrumFull.Sext6.Gen6.TopData.N4s0

namespace Gen6.Top

set_option Elab.async false

theorem node4_ok : fateOK repH (.node node4) = true := by
  refine fateOK_node repH _ node4_core ?_ ?_
  · rw [survOK, show node4.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node4g4, node4g5, node4g6, node4g7, node4g8] from rfl, show node4.box.headD 0 = 4 from rfl,
      show rangeZP 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node4_s0, node4_s1, node4_s2, node4_s3, node4_s4, node4_s5, node4_s6, node4_s7, node4_s8]
    decide
  · rw [show node4.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node4g4, node4g5, node4g6, node4g7, node4g8].flatten from rfl, show node4.h1 = [1, 1, 1, 1, 1, 1] from rfl, show node4.b = [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [-1, 0, 0, 0, 0, 1]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node4g4_ok, node4g5_ok, node4g6_ok, node4g7_ok, node4g8_ok]

end Gen6.Top
