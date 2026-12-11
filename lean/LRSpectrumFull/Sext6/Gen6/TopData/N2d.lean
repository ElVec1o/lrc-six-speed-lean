import LRSpectrumFull.Sext6.Gen6.TopData.RepH
import LRSpectrumFull.Sext6.Gen6.TopData.N2g5p0
import LRSpectrumFull.Sext6.Gen6.TopData.N2g5p1
import LRSpectrumFull.Sext6.Gen6.TopData.N2g6p0
import LRSpectrumFull.Sext6.Gen6.TopData.N2g6p1
import LRSpectrumFull.Sext6.Gen6.TopData.N2g6p2
import LRSpectrumFull.Sext6.Gen6.TopData.N2g7p0
import LRSpectrumFull.Sext6.Gen6.TopData.N2g7p1
import LRSpectrumFull.Sext6.Gen6.TopData.N2g8p0
import LRSpectrumFull.Sext6.Gen6.TopData.N2g8p1
import LRSpectrumFull.Sext6.Gen6.TopData.N2g9p0
import LRSpectrumFull.Sext6.Gen6.TopData.N2g10p0

namespace Gen6.Top

set_option Elab.async false

noncomputable def node2g5 : List TChild := node2g5p0 ++ node2g5p1

theorem node2g5_ok : node2g5.all (childOK1 repH [1, 1, 1, 1, 0, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node2g5, List.all_append, Bool.and_true, node2g5p0_ok, node2g5p1_ok]

noncomputable def node2g6 : List TChild := node2g6p0 ++ node2g6p1 ++ node2g6p2

theorem node2g6_ok : node2g6.all (childOK1 repH [1, 1, 1, 1, 0, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node2g6, List.all_append, Bool.and_true, node2g6p0_ok, node2g6p1_ok, node2g6p2_ok]

noncomputable def node2g7 : List TChild := node2g7p0 ++ node2g7p1

theorem node2g7_ok : node2g7.all (childOK1 repH [1, 1, 1, 1, 0, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node2g7, List.all_append, Bool.and_true, node2g7p0_ok, node2g7p1_ok]

noncomputable def node2g8 : List TChild := node2g8p0 ++ node2g8p1

theorem node2g8_ok : node2g8.all (childOK1 repH [1, 1, 1, 1, 0, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node2g8, List.all_append, Bool.and_true, node2g8p0_ok, node2g8p1_ok]

noncomputable def node2g9 : List TChild := node2g9p0

theorem node2g9_ok : node2g9.all (childOK1 repH [1, 1, 1, 1, 0, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node2g9, List.all_append, Bool.and_true, node2g9p0_ok]

noncomputable def node2g10 : List TChild := node2g10p0

theorem node2g10_ok : node2g10.all (childOK1 repH [1, 1, 1, 1, 0, 0] [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]) = true := by
  simp only [node2g10, List.all_append, Bool.and_true, node2g10p0_ok]

noncomputable def node2 : TNode where
  h1 := [1, 1, 1, 1, 0, 0]
  b := [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
  e := [0, 0, 0, 1, 0, 0]
  X := [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
  D := 4
  adj := [[3, -1, -1, 0, 0], [-1, 3, -1, 0, 0], [-1, -1, 3, 0, 0], [0, 0, 0, 4, 0], [0, 0, 0, 0, 4]]
  wn := [3, 3, 3, 3, 4, 4]
  balls := [{ t := [561304569741, 510434401223, 580146337799, 549755868186, 549755851454], r := 357913888 }, { t := [274877253999, 274879276744, 274877308826, 788267721714, 596975119146], r := 103320118 }, { t := [274879920423, 274877007508, 274877090636, 511296718523, 295966008750], r := 103319840 }, { t := [382092777629, 239139268063, 239140290458, 851725091762, 250269260096], r := 63020634 }]
  box := [5, 5, 5, 3, 3]
  fast := ⟨[(3, 0, 0, 0), (0, 2, 0, 1), (0, 2, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (3, 0, 1, 1), (0, 2, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (3, 0, 2, 2), (0, 0, 2, 3), (0, 0, 2, 4), (4, 0, 3, 3), (0, 0, 3, 4), (4, 0, 4, 4)], [(0, 1), (0, 1), (3, 0), (0, 0), (0, 0)], 4, 1, 41505161796341600256, 2421135159674378649600, 48, 16, 170632382681813352448, 108, [([(561304569741, 0), (510434401223, 0), (580146337799, 0), (549755868186, 0), (549755851454, 0)], 3458763483028466688), ([(274877253999, 0), (274879276744, 0), (274877308826, 0), (788267721714, 0), (596975119146, 0)], 288226263155415948), ([(274879920423, 0), (274877007508, 0), (274877090636, 0), (511296718523, 0), (295966008750, 0)], 288224712115891200), ([(382092777629, 0), (239139268063, 0), (239140290458, 0), (851725091762, 0), (250269260096, 0)], 107233208363572812)], [], [[], [], [], [], []]⟩
  groups := [([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), ([] : List TChild), node2g5, node2g6, node2g7, node2g8, node2g9, node2g10]

theorem node2_core : (rootS node2.h1 && nodeCore node2) = true := by decide +kernel

end Gen6.Top
