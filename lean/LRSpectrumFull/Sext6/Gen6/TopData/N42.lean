import LRSpectrumFull.Sext6.Gen6.TopData.N42s0
import LRSpectrumFull.Sext6.Gen6.TopData.N42s1

namespace Gen6.Top

set_option Elab.async false

theorem node42_ok : fateOK repH (.node node42) = true := by
  refine fateOK_node repH _ node42_core ?_ ?_
  · rw [survOK, show node42.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node42.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node42_s0, node42_s1, node42_s2, node42_s3, node42_s4, node42_s5, node42_s6, node42_s7, node42_s8, node42_s9, node42_s10]
    decide
  · rw [show node42.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node42.h1 = [4, 1, 1, 1, 1, 1] from rfl, show node42.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, -1, -1]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
