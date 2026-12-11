import LRSpectrumFull.Sext6.Gen6.TopData.N11s0

namespace Gen6.Top

set_option Elab.async false

theorem node11_ok : fateOK repH (.node node11) = true := by
  refine fateOK_node repH _ node11_core ?_ ?_
  · rw [survOK, show node11.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node11g3, node11g4, node11g5, node11g6] from rfl, show node11.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node11_s0, node11_s1, node11_s2, node11_s3, node11_s4, node11_s5, node11_s6]
    decide
  · rw [show node11.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node11g3, node11g4, node11g5, node11g6].flatten from rfl, show node11.h1 = [2, 2, 1, 1, 0, 0] from rfl, show node11.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 1, -1, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node11g3_ok, node11g4_ok, node11g5_ok, node11g6_ok]

end Gen6.Top
