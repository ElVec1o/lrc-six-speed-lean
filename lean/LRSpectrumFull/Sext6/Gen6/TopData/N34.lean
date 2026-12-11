import LRSpectrumFull.Sext6.Gen6.TopData.N34s0

namespace Gen6.Top

set_option Elab.async false

theorem node34_ok : fateOK repH (.node node34) = true := by
  refine fateOK_node repH _ node34_core ?_ ?_
  · rw [survOK, show node34.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node34.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node34_s0, node34_s1, node34_s2, node34_s3, node34_s4, node34_s5, node34_s6]
    decide
  · rw [show node34.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node34.h1 = [3, 2, 2, 2, 0, 0] from rfl, show node34.b = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 0], [-2, 1, 1, 1, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
