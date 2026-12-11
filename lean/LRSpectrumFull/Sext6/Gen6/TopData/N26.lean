import LRSpectrumFull.Sext6.Gen6.TopData.N26s0

namespace Gen6.Top

set_option Elab.async false

theorem node26_ok : fateOK repH (.node node26) = true := by
  refine fateOK_node repH _ node26_core ?_ ?_
  · rw [survOK, show node26.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node26g3, node26g4, node26g5, node26g6] from rfl, show node26.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node26_s0, node26_s1, node26_s2, node26_s3, node26_s4, node26_s5, node26_s6]
    decide
  · rw [show node26.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node26g3, node26g4, node26g5, node26g6].flatten from rfl, show node26.h1 = [3, 2, 1, 0, 0, 0] from rfl, show node26.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, -2, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node26g3_ok, node26g4_ok, node26g5_ok, node26g6_ok]

end Gen6.Top
