import LRSpectrumFull.Sext6.Gen6.TopData.N16s0
import LRSpectrumFull.Sext6.Gen6.TopData.N16s1

namespace Gen6.Top

set_option Elab.async false

theorem node16_ok : fateOK repH (.node node16) = true := by
  refine fateOK_node repH _ node16_core ?_ ?_
  · rw [survOK, show node16.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node16g5, node16g6, node16g7, node16g8, node16g9, node16g10] from rfl, show node16.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node16_s0, node16_s1, node16_s2, node16_s3, node16_s4, node16_s5, node16_s6, node16_s7, node16_s8, node16_s9, node16_s10]
    decide
  · rw [show node16.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node16g5, node16g6, node16g7, node16g8, node16g9, node16g10].flatten from rfl, show node16.h1 = [2, 2, 2, 1, 1, 1] from rfl, show node16.b = [[0, -1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, -1, 0, 1], [0, 1, 0, 0, -1, -1]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node16g5_ok, node16g6_ok, node16g7_ok, node16g8_ok, node16g9_ok, node16g10_ok]

end Gen6.Top
