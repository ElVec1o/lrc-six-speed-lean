import LRSpectrumFull.Sext6.Gen6.TopData.N19s0
import LRSpectrumFull.Sext6.Gen6.TopData.N19s1

namespace Gen6.Top

set_option Elab.async false

theorem node19_ok : fateOK repH (.node node19) = true := by
  refine fateOK_node repH _ node19_core ?_ ?_
  · rw [survOK, show node19.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node19.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node19_s0, node19_s1, node19_s2, node19_s3, node19_s4, node19_s5, node19_s6, node19_s7, node19_s8, node19_s9, node19_s10]
    decide
  · rw [show node19.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node19.h1 = [2, 2, 2, 2, 2, 1] from rfl, show node19.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [1, -1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -2]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
