import LRSpectrumFull.Sext6.Gen6.TopData.N35s0

namespace Gen6.Top

set_option Elab.async false

theorem node35_ok : fateOK repH (.node node35) = true := by
  refine fateOK_node repH _ node35_core ?_ ?_
  · rw [survOK, show node35.groups = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)] from rfl, show node35.box.headD 0 = 3 from rfl,
      show rangeZP 3 = [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, node35_s0, node35_s1, node35_s2, node35_s3, node35_s4, node35_s5, node35_s6]
    decide
  · rw [show node35.children = [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild)].flatten from rfl, show node35.h1 = [3, 3, 1, 0, 0, 0] from rfl, show node35.b = [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, 0, 0, 0, 0], [0, 1, -3, 0, 0, 0]] from rfl]
    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and]

end Gen6.Top
