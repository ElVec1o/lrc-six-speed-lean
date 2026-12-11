import LRSpectrumFull.Sext6.Gen6.TopData.N9s0
import LRSpectrumFull.Sext6.Gen6.TopData.N9s1
import LRSpectrumFull.Sext6.Gen6.TopData.N9s2

namespace Gen6.Top

set_option Elab.async false

theorem node9_ok : fateOK repH (.node node9) = true := by
  refine fateOK_node repH _ node9_core ?_ ?_
  · rw [survOK, show node9.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node9g6, node9g7, node9g8, node9g9, node9g10, node9g11, ([] : List TChild)] from rfl, show node9.box.headD 0 = 6 from rfl,
      show rangeZP 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node9_s0, node9_s1, node9_s2, node9_s3, node9_s4, node9_s5, node9_s6, node9_s7, node9_s8, node9_s9, node9_s10, node9_s11, node9_s12]
    decide
  · rw [show node9.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node9g6, node9g7, node9g8, node9g9, node9g10, node9g11, ([] : List TChild)].flatten from rfl, show node9.h1 = [2, 1, 1, 1, 1, 1] from rfl, show node9.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, -1, 0, 0, 1, 0], [0, -1, 0, 0, 0, 1], [1, 0, -1, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node9g6_ok, node9g7_ok, node9g8_ok, node9g9_ok, node9g10_ok, node9g11_ok]

end Gen6.Top
