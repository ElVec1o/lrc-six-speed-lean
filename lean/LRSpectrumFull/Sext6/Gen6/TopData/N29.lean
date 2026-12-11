import LRSpectrumFull.Sext6.Gen6.TopData.N29s0
import LRSpectrumFull.Sext6.Gen6.TopData.N29s1

namespace Gen6.Top

set_option Elab.async false

theorem node29_ok : fateOK repH (.node node29) = true := by
  refine fateOK_node repH _ node29_core ?_ ?_
  · rw [survOK, show node29.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node29g5, node29g6, node29g7, node29g8, node29g9, node29g10] from rfl, show node29.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node29_s0, node29_s1, node29_s2, node29_s3, node29_s4, node29_s5, node29_s6, node29_s7, node29_s8, node29_s9, node29_s10]
    decide
  · rw [show node29.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node29g5, node29g6, node29g7, node29g8, node29g9, node29g10].flatten from rfl, show node29.h1 = [3, 2, 1, 1, 1, 1] from rfl, show node29.b = [[0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 0, -1, 0, 0, 1], [1, -1, -1, 0, 0, 0], [0, 1, 0, -1, -1, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node29g5_ok, node29g6_ok, node29g7_ok, node29g8_ok, node29g9_ok, node29g10_ok]

end Gen6.Top
