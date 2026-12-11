import LRSpectrumFull.Sext6.Gen6.TopData.N21s0

namespace Gen6.Top

set_option Elab.async false

theorem node21_ok : fateOK repH (.node node21) = true := by
  refine fateOK_node repH _ node21_core ?_ ?_
  · rw [survOK, show node21.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node21g3, node21g4, node21g5, node21g6] from rfl, show node21.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node21_s0, node21_s1, node21_s2, node21_s3, node21_s4, node21_s5, node21_s6]
    decide
  · rw [show node21.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node21g3, node21g4, node21g5, node21g6].flatten from rfl, show node21.h1 = [3, 1, 1, 0, 0, 0] from rfl, show node21.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, -2, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node21g3_ok, node21g4_ok, node21g5_ok, node21g6_ok]

end Gen6.Top
