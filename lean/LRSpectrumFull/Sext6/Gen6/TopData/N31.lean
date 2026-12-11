import LRSpectrumFull.Sext6.Gen6.TopData.N31s0

namespace Gen6.Top

set_option Elab.async false

theorem node31_ok : fateOK repH (.node node31) = true := by
  refine fateOK_node repH _ node31_core ?_ ?_
  · rw [survOK, show node31.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), node31g3, node31g4, node31g5, node31g6] from rfl, show node31.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node31_s0, node31_s1, node31_s2, node31_s3, node31_s4, node31_s5, node31_s6]
    decide
  · rw [show node31.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), node31g3, node31g4, node31g5, node31g6].flatten from rfl, show node31.h1 = [3, 2, 2, 1, 0, 0] from rfl, show node31.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -1, 0, -1, 0, 0], [-1, 1, 1, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and, node31g3_ok, node31g4_ok, node31g5_ok, node31g6_ok]

end Gen6.Top
