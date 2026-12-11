import LRSpectrumFull.Sext6.Gen6.TopData.N40s0

namespace Gen6.Top

set_option Elab.async false

theorem node40_ok : fateOK repH (.node node40) = true := by
  refine fateOK_node repH _ node40_core ?_ ?_
  · rw [survOK, show node40.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node40.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node40_s0, node40_s1, node40_s2, node40_s3, node40_s4, node40_s5, node40_s6]
    decide
  · rw [show node40.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node40.h1 = [4, 1, 1, 1, 0, 0] from rfl, show node40.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, -1, -2, -1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
