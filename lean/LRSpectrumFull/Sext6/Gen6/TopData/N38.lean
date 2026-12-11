import LRSpectrumFull.Sext6.Gen6.TopData.N38s0

namespace Gen6.Top

set_option Elab.async false

theorem node38_ok : fateOK repH (.node node38) = true := by
  refine fateOK_node repH _ node38_core ?_ ?_
  · rw [survOK, show node38.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node38.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node38_s0, node38_s1, node38_s2, node38_s3, node38_s4, node38_s5, node38_s6]
    decide
  · rw [show node38.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node38.h1 = [4, 1, 0, 0, 0, 0] from rfl, show node38.b = [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -4, 0, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
