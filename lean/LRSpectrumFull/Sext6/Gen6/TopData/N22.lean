import LRSpectrumFull.Sext6.Gen6.TopData.N22s0

namespace Gen6.Top

set_option Elab.async false

theorem node22_ok : fateOK repH (.node node22) = true := by
  refine fateOK_node repH _ node22_core ?_ ?_
  · rw [survOK, show node22.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node22g3, node22g4, node22g5, node22g6] from rfl, show node22.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node22_s0, node22_s1, node22_s2, node22_s3, node22_s4, node22_s5, node22_s6]
    decide
  · rw [show node22.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node22g3, node22g4, node22g5, node22g6].flatten from rfl, show node22.h1 = [3, 1, 1, 1, 0, 0] from rfl, show node22.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, -1, -1, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node22g3_ok, node22g4_ok, node22g5_ok, node22g6_ok]

end Gen6.Top
