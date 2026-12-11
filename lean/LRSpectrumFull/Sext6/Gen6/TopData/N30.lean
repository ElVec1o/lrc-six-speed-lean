import LRSpectrumFull.Sext6.Gen6.TopData.N30s0

namespace Gen6.Top

set_option Elab.async false

theorem node30_ok : fateOK repH (.node node30) = true := by
  refine fateOK_node repH _ node30_core ?_ ?_
  · rw [survOK, show node30.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node30g3, node30g4, node30g5, ([] : List TChild)] from rfl, show node30.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node30_s0, node30_s1, node30_s2, node30_s3, node30_s4, node30_s5, node30_s6]
    decide
  · rw [show node30.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node30g3, node30g4, node30g5, ([] : List TChild)].flatten from rfl, show node30.h1 = [3, 2, 2, 0, 0, 0] from rfl, show node30.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [-2, 1, 2, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node30g3_ok, node30g4_ok, node30g5_ok]

end Gen6.Top
