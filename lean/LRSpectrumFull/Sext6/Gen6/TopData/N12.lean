import LRSpectrumFull.Sext6.Gen6.TopData.N12s0

namespace Gen6.Top

set_option Elab.async false

theorem node12_ok : fateOK repH (.node node12) = true := by
  refine fateOK_node repH _ node12_core ?_ ?_
  · rw [survOK, show node12.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node12g4, node12g5, node12g6, node12g7, node12g8] from rfl, show node12.box.headD 0 = 4 from rfl,
      show rangeZP 4 = [(0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node12_s0, node12_s1, node12_s2, node12_s3, node12_s4, node12_s5, node12_s6, node12_s7, node12_s8]
    decide
  · rw [show node12.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node12g4, node12g5, node12g6, node12g7, node12g8].flatten from rfl, show node12.h1 = [2, 2, 1, 1, 1, 0] from rfl, show node12.b = [[0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 1, 0, -1, -1, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node12g4_ok, node12g5_ok, node12g6_ok, node12g7_ok, node12g8_ok]

end Gen6.Top
