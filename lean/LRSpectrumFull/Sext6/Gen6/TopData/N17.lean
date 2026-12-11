import LRSpectrumFull.Sext6.Gen6.TopData.N17s0
import LRSpectrumFull.Sext6.Gen6.TopData.N17s1

namespace Gen6.Top

set_option Elab.async false

theorem node17_ok : fateOK repH (.node node17) = true := by
  refine fateOK_node repH _ node17_core ?_ ?_
  · rw [survOK, show node17.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node17g5, node17g6, node17g7, node17g8, node17g9, node17g10] from rfl, show node17.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node17_s0, node17_s1, node17_s2, node17_s3, node17_s4, node17_s5, node17_s6, node17_s7, node17_s8, node17_s9, node17_s10]
    decide
  · rw [show node17.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node17g5, node17g6, node17g7, node17g8, node17g9, node17g10].flatten from rfl, show node17.h1 = [2, 2, 2, 2, 1, 0] from rfl, show node17.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 0, 0, -2, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node17g5_ok, node17g6_ok, node17g7_ok, node17g8_ok, node17g9_ok, node17g10_ok]

end Gen6.Top
