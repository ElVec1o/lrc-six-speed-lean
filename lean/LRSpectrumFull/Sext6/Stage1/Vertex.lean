/-
# Six-speed Stage I: vertex lemmas (generated, 2026-12-10)

For each of the six triangles and each of its three vertices `q`, the point `c + ε q` satisfies
`Gge (1/6 - ε)` for `0 ≤ ε ≤ 1/42`.  This is the inclusion "triangle subset of the polygon" of
Lemma 14.7 restricted to the vertices (all that the lower bound for `ML` needs).
-/
import LRSpectrumFull.Sext6.Stage1.Basic

namespace LRSpectrumFull
namespace Sext6
namespace Stage1

theorem vtx1_1 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/6 : ℝ) + ε * (-1 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx1_2 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/6 : ℝ) + ε * (-1 : ℝ)) ((1/6 : ℝ) + ε * (2 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx1_3 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/6 : ℝ) + ε * (1 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx2_1 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/6 : ℝ) + ε * (-1 : ℝ)) ((1/3 : ℝ) + ε * (1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx2_2 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/6 : ℝ) + ε * (-1 : ℝ)) ((1/3 : ℝ) + ε * (4 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx2_3 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/6 : ℝ) + ε * (1 : ℝ)) ((1/3 : ℝ) + ε * (-2 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx3_1 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/3 : ℝ) + ε * (-2 : ℝ)) ((1/6 : ℝ) + ε * (5 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx3_2 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/3 : ℝ) + ε * (0 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx3_3 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/3 : ℝ) + ε * (1 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx4_1 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/2 : ℝ) + ε * (-3 : ℝ)) ((1/6 : ℝ) + ε * (5 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx4_2 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/2 : ℝ) + ε * (0 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx4_3 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/2 : ℝ) + ε * (1 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx5_1 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/2 : ℝ) + ε * (-3 : ℝ)) ((1/3 : ℝ) + ε * (4 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx5_2 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/2 : ℝ) + ε * (0 : ℝ)) ((1/3 : ℝ) + ε * (1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx5_3 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((1/2 : ℝ) + ε * (1 : ℝ)) ((1/3 : ℝ) + ε * (-2 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx6_1 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((2/3 : ℝ) + ε * (-1 : ℝ)) ((1/6 : ℝ) + ε * (2 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx6_2 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((2/3 : ℝ) + ε * (0 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

theorem vtx6_3 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/42) :
    Gge (1/6 - ε) ((2/3 : ℝ) + ε * (2 : ℝ)) ((1/6 : ℝ) + ε * (-1 : ℝ)) := by
  have hc : (0:ℝ) < 1/6 - ε := by linarith
  refine ⟨nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (0 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (1 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith),
    nd_ge_int (2 : ℤ) hc (by push_cast; linarith) (by push_cast; linarith)⟩

end Stage1
end Sext6
end LRSpectrumFull
