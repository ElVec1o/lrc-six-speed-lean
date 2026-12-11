import LRSpectrumFull.Sext6.Gen6.TopData.N7s0
import LRSpectrumFull.Sext6.Gen6.TopData.N7s1

namespace Gen6.Top

set_option Elab.async false

theorem node7_ok : fateOK repH (.node node7) = true := by
  refine fateOK_node repH _ node7_core ?_ ?_
  · rw [survOK, show node7.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node7g4, node7g5, node7g6, node7g7, node7g8] from rfl, show node7.box.headD 0 = 4 from rfl,
      show rangeZP 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node7_s0, node7_s1, node7_s2, node7_s3, node7_s4, node7_s5, node7_s6, node7_s7, node7_s8]
    decide
  · rw [show node7.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node7g4, node7g5, node7g6, node7g7, node7g8].flatten from rfl, show node7.h1 = [2, 1, 1, 1, 0, 0] from rfl, show node7.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, 0, -1, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node7g4_ok, node7g5_ok, node7g6_ok, node7g7_ok, node7g8_ok]

end Gen6.Top
