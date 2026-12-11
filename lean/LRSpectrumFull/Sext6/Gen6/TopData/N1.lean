import LRSpectrumFull.Sext6.Gen6.TopData.N1s0
import LRSpectrumFull.Sext6.Gen6.TopData.N1s1
import LRSpectrumFull.Sext6.Gen6.TopData.N1s2
import LRSpectrumFull.Sext6.Gen6.TopData.N1s3

namespace Gen6.Top

set_option Elab.async false

theorem node1_ok : fateOK repH (.node node1) = true := by
  refine fateOK_node repH _ node1_core ?_ ?_
  · rw [survOK, show node1.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node1g6, node1g7, node1g8, node1g9, node1g10, node1g11, ([] : List TChild)] from rfl, show node1.box.headD 0 = 6 from rfl,
      show rangeZP 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node1_s0, node1_s1, node1_s2, node1_s3, node1_s4, node1_s5, node1_s6, node1_s7, node1_s8, node1_s9, node1_s10, node1_s11, node1_s12]
    decide
  · rw [show node1.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node1g6, node1g7, node1g8, node1g9, node1g10, node1g11, ([] : List TChild)].flatten from rfl, show node1.h1 = [1, 1, 1, 0, 0, 0] from rfl, show node1.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node1g6_ok, node1g7_ok, node1g8_ok, node1g9_ok, node1g10_ok, node1g11_ok]

end Gen6.Top
