import LRSpectrumFull.Sext6.Gen6.TopData.N27s0

namespace Gen6.Top

set_option Elab.async false

theorem node27_ok : fateOK repH (.node node27) = true := by
  refine fateOK_node repH _ node27_core ?_ ?_
  · rw [survOK, show node27.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node27g3, node27g4, node27g5, node27g6] from rfl, show node27.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node27_s0, node27_s1, node27_s2, node27_s3, node27_s4, node27_s5, node27_s6]
    decide
  · rw [show node27.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node27g3, node27g4, node27g5, node27g6].flatten from rfl, show node27.h1 = [3, 2, 1, 1, 0, 0] from rfl, show node27.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 0, -1, 1, 0, 0], [1, -1, -1, 0, 0, 0], [0, 1, -1, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node27g3_ok, node27g4_ok, node27g5_ok, node27g6_ok]

end Gen6.Top
