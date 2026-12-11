import LRSpectrumFull.Sext6.Gen6.TopData.N43s0

namespace Gen6.Top

set_option Elab.async false

theorem node43_ok : fateOK repH (.node node43) = true := by
  refine fateOK_node repH _ node43_core ?_ ?_
  · rw [survOK, show node43.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node43.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node43_s0, node43_s1, node43_s2, node43_s3, node43_s4, node43_s5, node43_s6]
    decide
  · rw [show node43.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node43.h1 = [4, 2, 1, 0, 0, 0] from rfl, show node43.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 1, -2, 0, 0, 0], [1, -2, 0, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
