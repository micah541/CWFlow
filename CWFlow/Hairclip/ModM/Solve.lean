import CWFlow.Hairclip.ModM.HDefs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unit M (M0, algebra): `G·G⁻¹ = I` for the block formula, and the solve identity `x = H y`

`G = [[m₀₀, m₀₁, c₀], [m₀₁, m₁₁, c₁], [r₀, r₁, g₃₃]]` (rows `a, b, β`). With `det M ≠ 0` and `s ≠ 0`, the
block-formula entries `Hᵢⱼ` (`HDefs.lean`) satisfy `Σⱼ G_kj H_ij = δ_ki`. Hence the modulation system
`Σ_k x_k G_kj = y_j` (`j = 0, 1, 2`) gives `x_i = Σⱼ H_ij y_j` (`solve3`), and with the `E` matrix moved to the right,
`x = H(y − Eᵀx)` (`solve3_E`, the identity of `DESIGN_NUMMOD.md` §1).
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

variable (v : GV)

variable {v}

section
variable (hD : detM v ≠ 0)
include hD

theorem detI : detM v * idetM v = 1 := mul_inv_cancel₀ hD

theorem MMi00 : v.m00 * Mi00 v + v.m01 * Mi01 v = 1 := by
  have := detI hD; unfold Mi00 Mi01; unfold detM at this; linear_combination this
theorem MMi01 : v.m00 * Mi01 v + v.m01 * Mi11 v = 0 := by
  unfold Mi01 Mi11; ring
theorem MMi10 : v.m01 * Mi00 v + v.m11 * Mi01 v = 0 := by
  unfold Mi00 Mi01; ring
theorem MMi11 : v.m01 * Mi01 v + v.m11 * Mi11 v = 1 := by
  have := detI hD; unfold Mi01 Mi11; unfold detM at this; linear_combination this

theorem MMc0 : v.m00 * Mc0 v + v.m01 * Mc1 v = v.c0 := by
  unfold Mc0 Mc1
  linear_combination v.c0 * MMi00 hD + v.c1 * MMi01 hD
theorem MMc1 : v.m01 * Mc0 v + v.m11 * Mc1 v = v.c1 := by
  unfold Mc0 Mc1
  linear_combination v.c0 * MMi10 hD + v.c1 * MMi11 hD


/-- The nine entries of `G·Hᵀ = G·G⁻¹ = I` (row `k` of `G` against row `i` of `H`). -/
theorem GH00 : v.m00 * H00 v + v.m01 * H01 v + v.c0 * H02 v = 1 := by
  unfold H00 H01 H02 dHM00 dHM01 McS0 McS1
  linear_combination MMi00 hD + (ischur v * rM0 v) * MMc0 hD
theorem GH01 : v.m00 * H10 v + v.m01 * H11 v + v.c0 * H12 v = 0 := by
  unfold H10 H11 H12 dHM10 dHM11 McS0 McS1
  linear_combination MMi01 hD + (ischur v * rM1 v) * MMc0 hD
theorem GH02 : v.m00 * H20 v + v.m01 * H21 v + v.c0 * ischur v = 0 := by
  unfold H20 H21 McS0 McS1
  linear_combination (-ischur v) * MMc0 hD
theorem GH10 : v.m01 * H00 v + v.m11 * H01 v + v.c1 * H02 v = 0 := by
  unfold H00 H01 H02 dHM00 dHM01 McS0 McS1
  linear_combination MMi10 hD + (ischur v * rM0 v) * MMc1 hD
theorem GH11 : v.m01 * H10 v + v.m11 * H11 v + v.c1 * H12 v = 1 := by
  unfold H10 H11 H12 dHM10 dHM11 McS0 McS1
  linear_combination MMi11 hD + (ischur v * rM1 v) * MMc1 hD
theorem GH12 : v.m01 * H20 v + v.m11 * H21 v + v.c1 * ischur v = 0 := by
  unfold H20 H21 McS0 McS1
  linear_combination (-ischur v) * MMc1 hD
omit hD in
theorem sI (hS : schur v ≠ 0) : schur v * ischur v = 1 := mul_inv_cancel₀ hS

variable (hS : schur v ≠ 0)
include hS

theorem GH20 : v.r0 * H00 v + v.r1 * H01 v + v.g33 * H02 v = 0 := by
  have s1 := sI hS; unfold schur at s1
  unfold H00 H01 H02 dHM00 dHM01 McS0 McS1 rM0
  linear_combination (-(v.r0 * Mi00 v + v.r1 * Mi01 v)) * s1
theorem GH21 : v.r0 * H10 v + v.r1 * H11 v + v.g33 * H12 v = 0 := by
  have s1 := sI hS; unfold schur at s1
  unfold H10 H11 H12 dHM10 dHM11 McS0 McS1 rM1
  linear_combination (-(v.r0 * Mi01 v + v.r1 * Mi11 v)) * s1
theorem GH22 : v.r0 * H20 v + v.r1 * H21 v + v.g33 * ischur v = 1 := by
  have s1 := sI hS; unfold schur at s1
  unfold H20 H21 McS0 McS1
  linear_combination s1

/-- **The solve identity** (`DESIGN_NUMMOD.md` §1): if `Σ_k x_k G_kj = y_j` for `j = 0, 1, 2`, then
`x_i = Σⱼ H_ij y_j`. -/
theorem solve3 {x0 x1 x2 y0 y1 y2 : ℝ}
    (e0 : x0 * v.m00 + x1 * v.m01 + x2 * v.r0 = y0)
    (e1 : x0 * v.m01 + x1 * v.m11 + x2 * v.r1 = y1)
    (e2 : x0 * v.c0 + x1 * v.c1 + x2 * v.g33 = y2) :
    x0 = H00 v * y0 + H01 v * y1 + H02 v * y2 ∧ x1 = H10 v * y0 + H11 v * y1 + H12 v * y2 ∧
      x2 = H20 v * y0 + H21 v * y1 + ischur v * y2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination H00 v * e0 + H01 v * e1 + H02 v * e2 - x0 * GH00 hD - x1 * GH10 hD - x2 * GH20 hD hS
  · linear_combination H10 v * e0 + H11 v * e1 + H12 v * e2 - x0 * GH01 hD - x1 * GH11 hD - x2 * GH21 hD hS
  · linear_combination H20 v * e0 + H21 v * e1 + ischur v * e2 - x0 * GH02 hD - x1 * GH12 hD - x2 * GH22 hD hS

end

end CWFlow.Hairclip.ModM
