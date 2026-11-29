import CWFlow.Hairclip.SAD1.PW2NumB
import CWFlow.Hairclip.SAD1.PW2NumC
import CWFlow.Hairclip.SAD1.PW2Main2

/-!
# D1_L2 (fork M): the numeric facts `Nums2` and the `Reg2` hypotheses, by exact arithmetic

Records `writeup/lean_wp/D1_L2/` (LOG_M.md; pre-checks `tools/m_precheck.py`, `m_zone.py`, `m_link.py`). New file.
Every constant is rewritten by its exact value (`PW2NumB`, `PW2NumC`); `ln 2` enters only through `etap = 15/(8 ln 2)`,
bounded by `0 < etap ≤ 15/8/0.6931471803` (Mathlib `Real.log_two_gt_d9`); then `nlinarith`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M

theorem etap_le : PW1.etap ≤ 15 / 8 / 0.6931471803 := by
  unfold PW1.etap
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.log_two_gt_d9.le

theorem etap_sq_le : PW1.etap ^ 2 ≤ (15 / 8 / 0.6931471803) ^ 2 :=
  pow_le_pow_left₀ PW1.etap_pos.le etap_le 2

theorem div_log2 (x : ℝ) : x / Real.log 2 = x * (8 / 15) * PW1.etap := by
  unfold PW1.etap; have := PW1.log2_pos'; field_simp

/-- The square-root datum of `C2.of`. -/
theorem C2_of_le : C2.of ≤ Z1 / 4 * PW1.HFl / muS33g + (Z1 / 2) ^ 2 * PW1.HFl / (4 * dlF) + cHs3 / 2 * C2.HSl / muHs3
    + cHs2 / 2 * C2.HSl / muHs2 + WsO / 6 * Z1 * 3.6150e-10 := by
  unfold C2.of
  have hs : √(PW1.HFl * C2.HSl) ≤ 3.6150e-10 := by
    rw [Real.sqrt_le_left (by norm_num)]; unfold PW1.HFl C2.HSl; norm_num
  have hp : 0 ≤ WsO / 6 * Z1 := by unfold WsO Z1 PW0.FaO PW0.FbO; norm_num
  have := mul_le_mul_of_nonneg_left hs hp
  linarith

/-! ### GENERATED below (tools/m_gen_num.py) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem rExp2 : rExp 2 = 1 / 1000 := by simp [rExp]

theorem n_nn1_0 : 0 ≤ B.YC0C := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn1_1 : 0 ≤ B.YC1C := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn1_2 : 0 ≤ B.YC0S := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn1_3 : 0 ≤ B.YC1S := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn1_4 : 0 ≤ B.YC0O := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn1_5 : 0 ≤ B.YC1O := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn1 : 0 ≤ B.YC0C ∧ 0 ≤ B.YC1C ∧ 0 ≤ B.YC0S ∧ 0 ≤ B.YC1S ∧ 0 ≤ B.YC0O ∧ 0 ≤ B.YC1O := ⟨n_nn1_0, n_nn1_1, n_nn1_2, n_nn1_3, n_nn1_4, n_nn1_5⟩

theorem n_nn2_0 : 0 ≤ B.YC2C + (C1.LY2C + S2C) := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn2_1 : 0 ≤ B.YC2C + (C1.LY2C + S2C) := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn2_2 : 0 ≤ B.YC2S + (C1.LY2S + S2S) := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn2_3 : 0 ≤ B.YC2S + (L2M + S2M) := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn2_4 : 0 ≤ B.YC2O + (C1.LY2O + S2O) := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_nn2 : 0 ≤ B.YC2C + (C1.LY2C + S2C) ∧ 0 ≤ B.YC2C + (C1.LY2C + S2C) ∧ 0 ≤ B.YC2S + (C1.LY2S + S2S) ∧ 0 ≤ B.YC2S + (L2M + S2M) ∧ 0 ≤ B.YC2O + (C1.LY2O + S2O) := ⟨n_nn2_0, n_nn2_1, n_nn2_2, n_nn2_3, n_nn2_4⟩

theorem n_kn_0 : 0 ≤ D3.k0 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_kn_1 : 0 ≤ D3.k1 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_kn_2 : 0 ≤ D3.k2 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_kn : 0 ≤ D3.k0 ∧ 0 ≤ D3.k1 ∧ 0 ≤ D3.k2 := ⟨n_kn_0, n_kn_1, n_kn_2⟩

theorem n_r0 : PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) YaL (cp2 0) 0 0 ≤ 9.5088494864409e4 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_q0 : B.YC0C ≤ 3.0154376213665e0 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_q1 : B.YC1C ≤ 1.1855212858759e2 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_r1 : ((28 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) YaL (cp2 1) 0 0 ≤ e28 * Asm2.Gh22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_r2 : ((40 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) Y1L (cp2 2) P1a P2a ≤ e28 * Asm2.Gh22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_r3 : ((50 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2C + (C1.LY2C + S2C)) Y1L (cp2 3) 0 0 ≤ e28 * Asm2.Gh22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_r4 : ((60 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2S + (C1.LY2S + S2S)) Y1L (cp2 4) 0 0 ≤ e28 * Asm2.Gh22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_r5 : ((175 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2S + (C1.LY2S + S2S)) Y2L (cp2 5) P1b P2b ≤ e28 * Asm2.Gh22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_r6 : ((250 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2S + (L2M + S2M)) Y2L (cp2 6) 0 0 ≤ e28 * Asm2.Gh22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_r7 : ((350 : ℝ) ^ 4)⁻¹ * PW0.Ghat (B.YC2O + (C1.LY2O + S2O)) Y2L (cp2 7) 0 0 ≤ e28 * Asm2.Gh22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_c0C : ((28 : ℝ) ^ 4)⁻¹ * B.YC0C ≤ e28 * G20 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_c0S : ((60 : ℝ) ^ 4)⁻¹ * B.YC0S ≤ e28 * G20 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_c0O : ((350 : ℝ) ^ 4)⁻¹ * B.YC0O ≤ e28 * G20 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_c1C : ((28 : ℝ) ^ 4)⁻¹ * B.YC1C ≤ e28 * G21 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_c1S : ((60 : ℝ) ^ 4)⁻¹ * B.YC1S ≤ e28 * G21 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_c1O : ((350 : ℝ) ^ 4)⁻¹ * B.YC1O ≤ e28 * G21 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_d0 : (bcR + Asm2.deltaTop + Asm2.delta24) * Asm0.aminR + B.UC + SUC ≤ 2 * Asm0.aminR := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_dC : rExp 2 * ac ≤ 2 * ac - B.UC - SUC - cp2 1 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_d2 : rExp 2 * ac ≤ 2 * ac - B.UC - SUC - cp2 2 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_dR : rExp 2 * ac ≤ 2 * ac - B.UC - SUR - cp2 3 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_dS : rExp 2 * ac ≤ 2 * PW0.aS - B.US - SUR - cp2 4 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_d5 : rExp 2 * ac ≤ 2 * PW0.aS - B.US - SUR - cp2 5 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_dM : rExp 2 * ac ≤ 2 * PW0.aS - B.US - SUR - cp2 6 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_dO : 0 ≤ 2 * PW0.aO - B.UO - SUO - cp2 7 - D3.dl * PW0.aO := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_k0 : D3.k0 ≤ kap20 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_k1 : D3.k1 ≤ kap21 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_k2r : D3.k2 + C1.of + (Z1 / 4 * PW1.HFl / muS33g + (Z1 / 2) ^ 2 * PW1.HFl / (4 * dlF) + cHs3 / 2 * C2.HSl / muHs3 + cHs2 / 2 * C2.HSl / muHs2 + WsO / 6 * Z1 * 3.6150e-10) + Y2L * supRho ≤ kap22 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_fw : C1.fw + C2.fw ≤ Asm2.footw2 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hYc : B.YC3C + (C1.LY3C + S3C) ≤ YaL := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hYr : B.YC3C + (C1.LY3C + S3R) ≤ Y1L := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hYs : B.YC3S + (C1.LY3S + S3S) ≤ Y1L := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hYo : B.YC3O + (C1.LY3O + S3O) ≤ Y2L := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hU : C2.KU2 * WsO ^ 2 ≤ C2.KU1 * WsS ^ 2 := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hF : (5.6631530503167e3 : ℝ) ≤ Y2L := by
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_ha : CAa B.YC3S ≤ 8.4096366057958e2 + 1.1901112992203e1 / Real.log 2 := by
  simp only [div_log2]
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hb : CBa ≤ 2.2013882107988e1 + 1.031900729494e0 / Real.log 2 := by
  simp only [div_log2]
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hc : CCa ≤ 2.2013882106975e0 + 1.0319007237768e-1 / Real.log 2 := by
  simp only [div_log2]
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

theorem n_hd : CAb B.YC3S ≤ 1.8059374786437e3 + 0 / Real.log 2 := by
  simp only [div_log2]
  try simp only [S2C, S3C, SUC, S3R, SUR, S2S, S3S, S2O, S3O, SUO, Qm, S2M, L2M, CAa, CBa, CCa, CAb]
  try simp only [YC0C_eq, YC1C_eq, YC2C_eq, YC3C_eq, UC_eq, YC0S_eq, YC1S_eq, YC2S_eq, YC3S_eq, US_eq, YC0O_eq, YC1O_eq, YC2O_eq, YC3O_eq, UO_eq, C1_LY2C_eq, C1_LY3C_eq, C1_LY2S_eq, C1_LY3S_eq, C1_LY2O_eq, C1_LY3O_eq, C1_LY3a_eq, C1_LY3b_eq, C1_K21_eq, C1_K22_eq, C1_Bq1_eq, C1_Bq2_eq, C1_fw_eq, C1_of_eq, C2_KG1_eq, C2_KQ1_eq, C2_KR1_eq, C2_KU1_eq, C2_KG2_eq, C2_KQ2_eq, C2_KR2_eq, C2_KU2_eq, C2_fw_eq, D3_k0_eq, D3_k1_eq, D3_k2_eq, D3_dl_eq, rExp2]
  norm_num [PW0.Ghat, cp2, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, P1a, P2a, P1b, P2b, YaL, Y1L, Y2L, e28, Asm2.Gh22, G20, G21, kap20, kap21, kap22, ac, PW0.aS, PW0.aO, Asm0.aminR, Asm2.deltaTop, Asm2.delta24, supRho, Asm2.footw2, Z1, cHs2, cHs3, muHs2, muHs3, WsC, WsS, WsO, PW0.FaC, PW0.FbC, PW0.FaS, PW0.FbS, PW0.FaO, PW0.FbO, W2S, PW1.HFl, C2.HSl, dlF, muS33g, rExp2] <;> nlinarith [PW1.etap_pos, etap_le, etap_sq_le]

/-- **The numeric facts of `pw2_of_specs`.** -/
theorem nums2 : Nums2 B.YC0C B.YC1C B.YC2C B.UC B.YC0S B.YC1S B.YC2S B.US B.YC0O B.YC1O B.YC2O B.UO (C1.LY2C + S2C) (C1.LY2C + S2C) (C1.LY2S + S2S) (L2M + S2M) (C1.LY2O + S2O) SUC SUR SUR SUR SUO C1.fw C2.fw C1.of C2.of D3.k0 D3.k1 D3.k2 D3.dl where
  nn := n_nn1
  nn2 := n_nn2
  kn := n_kn
  r0 := n_r0
  q0 := n_q0
  q1 := n_q1
  r1 := n_r1
  r2 := n_r2
  r3 := n_r3
  r4 := n_r4
  r5 := n_r5
  r6 := n_r6
  r7 := n_r7
  c0C := n_c0C
  c0S := n_c0S
  c0O := n_c0O
  c1C := n_c1C
  c1S := n_c1S
  c1O := n_c1O
  d0 := n_d0
  dC := n_dC
  d2 := n_d2
  dR := n_dR
  dS := n_dS
  d5 := n_d5
  dM := n_dM
  dO := n_dO
  k0 := n_k0
  k1 := n_k1
  k2 := le_trans (by have := C2_of_le; linarith) n_k2r
  fw := n_fw

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.nums2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nums2

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
