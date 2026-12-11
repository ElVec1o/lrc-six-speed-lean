import LRSpectrumFull.Sext6.Gen6.TopData.N15s0

namespace Gen6.Top

set_option Elab.async false

theorem node15_ok : fateOK repH (.node node15) = true := by
  refine fateOK_node repH _ node15_core ?_ ?_
  · rw [survOK, show node15.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node15g3, node15g4, node15g5, node15g6] from rfl, show node15.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node15_s0, node15_s1, node15_s2, node15_s3, node15_s4, node15_s5, node15_s6]
    decide
  · rw [show node15.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node15g3, node15g4, node15g5, node15g6].flatten from rfl, show node15.h1 = [2, 2, 2, 1, 1, 0] from rfl, show node15.b = [[0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0], [0, 1, 0, -1, -1, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node15g3_ok, node15g4_ok, node15g5_ok, node15g6_ok]

end Gen6.Top
