import LRSpectrumFull.Sext6.Gen6.TopData.N24s0
import LRSpectrumFull.Sext6.Gen6.TopData.N24s1

namespace Gen6.Top

set_option Elab.async false

theorem node24_ok : fateOK repH (.node node24) = true := by
  refine fateOK_node repH _ node24_core ?_ ?_
  · rw [survOK, show node24.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node24g5, node24g6, node24g7, node24g8, node24g9, node24g10] from rfl, show node24.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node24_s0, node24_s1, node24_s2, node24_s3, node24_s4, node24_s5, node24_s6, node24_s7, node24_s8, node24_s9, node24_s10]
    decide
  · rw [show node24.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node24g5, node24g6, node24g7, node24g8, node24g9, node24g10].flatten from rfl, show node24.h1 = [3, 1, 1, 1, 1, 1] from rfl, show node24.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, 0, -1, -1]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node24g5_ok, node24g6_ok, node24g7_ok, node24g8_ok, node24g9_ok, node24g10_ok]

end Gen6.Top
