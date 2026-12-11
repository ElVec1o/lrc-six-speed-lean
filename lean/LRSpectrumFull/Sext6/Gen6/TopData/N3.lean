import LRSpectrumFull.Sext6.Gen6.TopData.N3s0
import LRSpectrumFull.Sext6.Gen6.TopData.N3s1

namespace Gen6.Top

set_option Elab.async false

theorem node3_ok : fateOK repH (.node node3) = true := by
  refine fateOK_node repH _ node3_core ?_ ?_
  · rw [survOK, show node3.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node3g6, node3g7, node3g8, node3g9, node3g10, node3g11, node3g12] from rfl, show node3.box.headD 0 = 6 from rfl,
      show rangeZP 6 = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node3_s0, node3_s1, node3_s2, node3_s3, node3_s4, node3_s5, node3_s6, node3_s7, node3_s8, node3_s9, node3_s10, node3_s11, node3_s12]
    decide
  · rw [show node3.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node3g6, node3g7, node3g8, node3g9, node3g10, node3g11, node3g12].flatten from rfl, show node3.h1 = [1, 1, 1, 1, 1, 0] from rfl, show node3.b = [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node3g6_ok, node3g7_ok, node3g8_ok, node3g9_ok, node3g10_ok, node3g11_ok, node3g12_ok]

end Gen6.Top
