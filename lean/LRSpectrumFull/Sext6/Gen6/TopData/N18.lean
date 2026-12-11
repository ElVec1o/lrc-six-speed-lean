import LRSpectrumFull.Sext6.Gen6.TopData.N18s0

namespace Gen6.Top

set_option Elab.async false

theorem node18_ok : fateOK repH (.node node18) = true := by
  refine fateOK_node repH _ node18_core ?_ ?_
  · rw [survOK, show node18.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node18.box.headD 0 = 5 from rfl,
      show rangeZP 5 = [(0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node18_s0, node18_s1, node18_s2, node18_s3, node18_s4, node18_s5, node18_s6, node18_s7, node18_s8, node18_s9, node18_s10]
    decide
  · rw [show node18.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node18.h1 = [2, 2, 2, 2, 1, 1] from rfl, show node18.b = [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [1, -1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 1], [0, 1, 0, 0, -1, -1]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
