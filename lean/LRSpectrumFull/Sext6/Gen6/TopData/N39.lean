import LRSpectrumFull.Sext6.Gen6.TopData.N39s0

namespace Gen6.Top

set_option Elab.async false

theorem node39_ok : fateOK repH (.node node39) = true := by
  refine fateOK_node repH _ node39_core ?_ ?_
  · rw [survOK, show node39.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node39g3, node39g4, node39g5, node39g6] from rfl, show node39.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node39_s0, node39_s1, node39_s2, node39_s3, node39_s4, node39_s5, node39_s6]
    decide
  · rw [show node39.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node39g3, node39g4, node39g5, node39g6].flatten from rfl, show node39.h1 = [4, 1, 1, 0, 0, 0] from rfl, show node39.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -2, -2, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node39g3_ok, node39g4_ok, node39g5_ok, node39g6_ok]

end Gen6.Top
