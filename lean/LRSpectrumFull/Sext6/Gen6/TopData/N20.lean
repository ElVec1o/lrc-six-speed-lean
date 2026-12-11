import LRSpectrumFull.Sext6.Gen6.TopData.N20s0

namespace Gen6.Top

set_option Elab.async false

theorem node20_ok : fateOK repH (.node node20) = true := by
  refine fateOK_node repH _ node20_core ?_ ?_
  · rw [survOK, show node20.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node20g3, node20g4, node20g5, node20g6] from rfl, show node20.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node20_s0, node20_s1, node20_s2, node20_s3, node20_s4, node20_s5, node20_s6]
    decide
  · rw [show node20.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node20g3, node20g4, node20g5, node20g6].flatten from rfl, show node20.h1 = [3, 1, 0, 0, 0, 0] from rfl, show node20.b = [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -3, 0, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node20g3_ok, node20g4_ok, node20g5_ok, node20g6_ok]

end Gen6.Top
