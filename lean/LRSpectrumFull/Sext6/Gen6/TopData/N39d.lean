import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N39g3p0
import LRSpectrumFull.Sext6.Gen6.TopData.N39g4p0
import LRSpectrumFull.Sext6.Gen6.TopData.N39g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N39g6p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node39g3 : List TChild := node39g3p0

theorem node39g3_ok : node39g3.all (childOK1 repH [4, 1, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -2, -2, 0, 0, 0]]) = true := by
  simp only [node39g3, List.all_append, Bool.and_true, node39g3p0_ok]

noncomputable def node39g4 : List TChild := node39g4p0

theorem node39g4_ok : node39g4.all (childOK1 repH [4, 1, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -2, -2, 0, 0, 0]]) = true := by
  simp only [node39g4, List.all_append, Bool.and_true, node39g4p0_ok]

noncomputable def node39g5 : List TChild := node39g5p0

theorem node39g5_ok : node39g5.all (childOK1 repH [4, 1, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -2, -2, 0, 0, 0]]) = true := by
  simp only [node39g5, List.all_append, Bool.and_true, node39g5p0_ok]

noncomputable def node39g6 : List TChild := node39g6p0

theorem node39g6_ok : node39g6.all (childOK1 repH [4, 1, 1, 0, 0, 0] [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -2, -2, 0, 0, 0]]) = true := by
  simp only [node39g6, List.all_append, Bool.and_true, node39g6p0_ok]

noncomputable def node39 : TNode where
  h1 := [4, 1, 1, 0, 0, 0]
  b := [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, -1, 1, 0, 0, 0], [1, -2, -2, 0, 0, 0]]
  e := [0, 0, 1, 0, 0, 0]
  X := [[0, 0, 0, 2, 1], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]
  D := 18
  adj := [[18, 0, 0, 0, 0], [0, 18, 0, 0, 0], [0, 0, 18, 0, 0], [0, 0, 0, 9, 0], [0, 0, 0, 0, 2]]
  wn := [2, 17, 17, 18, 18, 18]
  balls := [{ t := [549756057270, 549755735095, 549756121677, 541563040111, 549065285435], r := 357913640 }, { t := [420679269821, 552234891558, 678832744131, 963746143386, 274877787105], r := 231862251 }]
  box := [3, 3, 3, 5, 11]
  fast := ⟨[(18, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (18, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (18, 0, 2, 2), (0, 0, 2, 3), (0, 0, 2, 4), (9, 0, 3, 3), (0, 0, 3, 4), (2, 0, 4, 4)], [(0, 0), (0, 0), (0, 0), (9, 0), (0, 4)], 18, 1, 41505104278168070400, 10895108218534703923200, 972, 324, 767845722068160086016, 486, [([(549756057270, 0), (549755735095, 0), (549756121677, 0), (541563040111, 0), (549065285435, 0)], 3458758689847339200), ([(420679269821, 0), (552234891558, 0), (678832744131, 0), (963746143386, 0), (274877787105, 0)], 1451522792847249027)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), node39g3, node39g4, node39g5, node39g6]

theorem node39_core : (rootS node39.h1 && nodeCore node39) = true := by decide +kernel

end Gen6.Top
