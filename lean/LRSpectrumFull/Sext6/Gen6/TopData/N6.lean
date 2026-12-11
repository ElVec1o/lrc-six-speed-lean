import LRSpectrumFull.Sext6.Gen6.TopData.N6s0

namespace Gen6.Top

set_option Elab.async false

theorem node6_ok : fateOK repH (.node node6) = true := by
  refine fateOK_node repH _ node6_core ?_ ?_
  · rw [survOK, show node6.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node6g3, node6g4, node6g5, node6g6] from rfl, show node6.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node6_s0, node6_s1, node6_s2, node6_s3, node6_s4, node6_s5, node6_s6]
    decide
  · rw [show node6.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node6g3, node6g4, node6g5, node6g6].flatten from rfl, show node6.h1 = [2, 1, 1, 0, 0, 0] from rfl, show node6.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, -1, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node6g3_ok, node6g4_ok, node6g5_ok, node6g6_ok]

end Gen6.Top
