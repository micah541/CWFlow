import CWFlow.Hairclip.H6.Arc

/-!
# WP-7: the numbers of the H6 closure (v44), kernel-checked

The closure table of `zone3.py:161–207` (`zone3_interface.json` `cone_family.H6.at_Bhat_ref`), evaluated at the
Lean deviations `devC`, `devF` (`H6/Arc.lean`) and the U-fine strip values `(0.10151, 0.047685, 0.054146)`:

| item | Lean bound | zone3 (certified) | against |
|---|---|---|---|
| cone slope | `0.1016` | `0.101503` (U-fine; covered `0.087530`) | `¼` |
| cone `K₂` | `0.0707` | `0.070639` | `0.18` |
| cone `K₃` | `0.0718` | `0.071698` | `0.18` |
| far slope | `0.0876` | `0.087530` | `¼` |
| far `K₂` | `0.1313` | `0.131253` | `0.3` |
| far `K₃` | `0.1614` | `0.161215` | `0.3` |

Smallest margin: far `K₃`, `0.3/0.1614 = ×1.859` (zone3: `×1.8609`).

`tan(arctan s + d)` is bounded by `(s + d)/(1 − d²/2 − s d)` (`tanAdd_bounds`, from `sin d ≤ d`,
`cos d ≥ 1 − d²/2`); square roots by `√x ≤ y ⇐ x ≤ y²`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.H6

open Step3

/-! ### `tan(arctan s + d)` -/

theorem tanAdd_bounds {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hD : 0 < 1 - d ^ 2 / 2 - s * d) :
    0 ≤ tanAdd s d ∧ tanAdd s d ≤ (s + d) / (1 - d ^ 2 / 2 - s * d) := by
  have hr : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsin : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.two_le_pi])
  have hsin' : Real.sin d ≤ d := Real.sin_le hd
  have hcos : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
  have hcos' : Real.cos d ≤ 1 := Real.cos_le_one d
  have hsd : s * Real.sin d ≤ s * d := mul_le_mul_of_nonneg_left hsin' hs
  have hden : 1 - d ^ 2 / 2 - s * d ≤ Real.cos d - s * Real.sin d := by linarith
  have hden0 : 0 < Real.cos d - s * Real.sin d := lt_of_lt_of_le hD hden
  have key : tanAdd s d = (s * Real.cos d + Real.sin d) / (Real.cos d - s * Real.sin d) := by
    unfold tanAdd
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_arctan, Real.cos_arctan]
    have e1 : s / √(1 + s ^ 2) * Real.cos d + 1 / √(1 + s ^ 2) * Real.sin d =
        (s * Real.cos d + Real.sin d) / √(1 + s ^ 2) := by field_simp
    have e2 : 1 / √(1 + s ^ 2) * Real.cos d - s / √(1 + s ^ 2) * Real.sin d =
        (Real.cos d - s * Real.sin d) / √(1 + s ^ 2) := by field_simp
    rw [e1, e2, div_div_div_cancel_right₀ hr.ne']
  have hnum0 : 0 ≤ s * Real.cos d + Real.sin d := by
    have : 0 ≤ Real.cos d := by nlinarith
    positivity
  have hnum : s * Real.cos d + Real.sin d ≤ s + d := by nlinarith
  rw [key]
  refine ⟨div_nonneg hnum0 hden0.le, ?_⟩
  rw [div_le_div_iff₀ hden0 hD]
  nlinarith

/-! ### Square roots and the piece bound -/

theorem sqrt_le_q {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := (Real.sqrt_le_left hy).2 h

theorem sq1_nonneg (s : ℝ) : 0 ≤ sq1 s := by unfold sq1; positivity

theorem p32_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p32 x := by unfold p32; positivity

theorem p32_le {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (h : √x ≤ y) : p32 x ≤ x * y := by
  unfold p32; exact mul_le_mul_of_nonneg_left h hx

theorem p32_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : p32 x ≤ p32 y := by
  unfold p32
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _) (hx.trans hxy)

theorem sq1_le {s S : ℝ} (h0 : 0 ≤ s) (h : s ≤ S) : sq1 s ≤ 1 + S ^ 2 := by
  unfold sq1; nlinarith

theorem piece_nonneg {Lx sx kx Lm n3m g3m sm len : ℝ} (hL : 0 ≤ Lx / Lm) (hs : 0 ≤ sx + sm)
    (hn : 0 ≤ n3m + g3m) : 0 ≤ piece Lx sx kx Lm n3m g3m sm len := by
  unfold piece
  have := sq1_nonneg sx
  have := p32_nonneg hL
  positivity

theorem piece_le {Lx sx kx Lm n3m g3m sm len A R P Q Sx Sm K : ℝ} (hsx0 : 0 ≤ sx) (hsx : sx ≤ Sx)
    (hsm0 : 0 ≤ sm) (hsm : sm ≤ Sm) (hk0 : 0 ≤ kx) (hk : kx ≤ K) (hA : sq1 sx ≤ A) (hR : √(√(sq1 sm)) ≤ R)
    (hL : 0 ≤ Lx / Lm) (hP : p32 (Lx / Lm) ≤ P) (hQ : √(len / Lx) ≤ Q) (hn : 0 ≤ n3m + g3m) :
    piece Lx sx kx Lm n3m g3m sm len ≤ A ^ 2 * (R * P * (n3m + g3m) + 3 * (Sx + Sm) * K ^ 2 * Q) := by
  unfold piece
  have hA0 := sq1_nonneg sx
  have hR0 : 0 ≤ √(√(sq1 sm)) := Real.sqrt_nonneg _
  have hP0 := p32_nonneg hL
  have hQ0 : 0 ≤ √(len / Lx) := Real.sqrt_nonneg _
  have t1 : √(√(sq1 sm)) * p32 (Lx / Lm) * (n3m + g3m) ≤ R * P * (n3m + g3m) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hR hP hP0 (hR0.trans hR)) hn
  have hk2 : kx ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk0 hk 2
  have t2 : 3 * (sx + sm) * kx ^ 2 * √(len / Lx) ≤ 3 * (Sx + Sm) * K ^ 2 * Q := by
    apply mul_le_mul _ hQ hQ0 (by nlinarith [sq_nonneg K])
    exact mul_le_mul (by linarith) hk2 (sq_nonneg _) (by linarith)
  have hsum0 : 0 ≤ √(√(sq1 sm)) * p32 (Lx / Lm) * (n3m + g3m) + 3 * (sx + sm) * kx ^ 2 * √(len / Lx) := by
    positivity
  exact mul_le_mul (pow_le_pow_left₀ hA0 hA 2) (add_le_add t1 t2) hsum0 (by positivity)

/-! ### The slopes -/

theorem s0_eq : coneFam.s0 = 8 / 100 := by norm_num [coneFam]
theorem s0f_eq : farFam.s0 = 8 / 100 := by norm_num [farFam]

theorem maxd1 : max devC.d1 devF.d1 = 0.007481 := by norm_num [devC, devF]

theorem sCov_bounds : 0 ≤ sCov devC devF ∧ sCov devC devF ≤ 0.08754 := by
  unfold sCov
  rw [maxd1, s0_eq]
  obtain ⟨h0, h1⟩ := tanAdd_bounds (s := 8 / 100) (d := 0.007481) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨h0, h1.trans (by norm_num)⟩

theorem smc_bounds : 0 ≤ tanAdd coneFam.s0 devC.d1 ∧ tanAdd coneFam.s0 devC.d1 ≤ 0.08754 := by
  rw [s0_eq]
  obtain ⟨h0, h1⟩ := tanAdd_bounds (s := 8 / 100) (d := devC.d1) (by norm_num) (by norm_num [devC])
    (by norm_num [devC]) (by norm_num [devC])
  exact ⟨h0, h1.trans (by norm_num [devC])⟩

theorem smf_bounds : 0 ≤ tanAdd farFam.s0 devF.d1 ∧ tanAdd farFam.s0 devF.d1 ≤ 0.08441 := by
  rw [s0f_eq]
  obtain ⟨h0, h1⟩ := tanAdd_bounds (s := 8 / 100) (d := devF.d1) (by norm_num) (by norm_num [devF])
    (by norm_num [devF]) (by norm_num [devF])
  exact ⟨h0, h1.trans (by norm_num [devF])⟩

/-! ### Square-root constants -/

theorem r_s0 : √(sq1 (8 / 100)) ≤ 1.0032 := sqrt_le_q (by norm_num) (by norm_num [sq1])
theorem p32_s0 : p32 (sq1 (8 / 100)) ≤ sq1 (8 / 100) * 1.0032 :=
  p32_le (sq1_nonneg _) (by norm_num) r_s0
theorem sq1_sCov : sq1 (sCov devC devF) ≤ 1.0076633 :=
  (sq1_le sCov_bounds.1 sCov_bounds.2).trans (by norm_num)
theorem p32_sCov : p32 (sq1 (sCov devC devF)) ≤ 1.0076633 * 1.00383 :=
  (p32_mono (sq1_nonneg _) sq1_sCov).trans (p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num)))
theorem R_c : √(√(sq1 (tanAdd coneFam.s0 devC.d1))) ≤ 1.00192 := by
  have h1 : sq1 (tanAdd coneFam.s0 devC.d1) ≤ 1 + 0.08754 ^ 2 := sq1_le smc_bounds.1 smc_bounds.2
  have h2 : √(sq1 (tanAdd coneFam.s0 devC.d1)) ≤ 1.00383 :=
    (Real.sqrt_le_sqrt h1).trans (sqrt_le_q (by norm_num) (by norm_num))
  exact (Real.sqrt_le_sqrt h2).trans (sqrt_le_q (by norm_num) (by norm_num))
theorem R_f : √(√(sq1 (tanAdd farFam.s0 devF.d1))) ≤ 1.00178 := by
  have h1 : sq1 (tanAdd farFam.s0 devF.d1) ≤ 1 + 0.08441 ^ 2 := sq1_le smf_bounds.1 smf_bounds.2
  have h2 : √(sq1 (tanAdd farFam.s0 devF.d1)) ≤ 1.00356 :=
    (Real.sqrt_le_sqrt h1).trans (sqrt_le_q (by norm_num) (by norm_num))
  exact (Real.sqrt_le_sqrt h2).trans (sqrt_le_q (by norm_num) (by norm_num))
theorem P_one {L : ℝ} (hL : L ≠ 0) : p32 (L / L) ≤ 1 := by simp [p32, div_self hL]
theorem P_cf : p32 (50 / 113) ≤ 50 / 113 * 0.6652 := p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num))
theorem P_fc : p32 (113 / 50) ≤ 113 / 50 * 1.50334 := p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num))

/-! ### `K₂` -/

theorem kCovC_le : 0 ≤ kCovC devC devF ∧ kCovC devC devF ≤ 0.06985 := by
  unfold kCovC
  rw [s0_eq]
  have hm : max devC.d2 (coneFam.Lrel / farFam.Lrel * devF.d2) = 0.03956 := by
    norm_num [devC, devF, coneFam, farFam]
  have hm2 : coneFam.m2 = 3 / 100 := by norm_num [coneFam]
  rw [hm, hm2]
  have := p32_nonneg (sq1_nonneg (8 / 100))
  refine ⟨by positivity, ?_⟩
  calc p32 (sq1 (8 / 100)) * (3 / 100) + 0.03956 ≤ sq1 (8 / 100) * 1.0032 * (3 / 100) + 0.03956 := by
        gcongr; exact p32_s0
    _ ≤ 0.06985 := by norm_num [sq1]

theorem kCovF_le : 0 ≤ kCovF devC devF ∧ kCovF devC devF ≤ 0.1298 := by
  unfold kCovF
  rw [s0f_eq]
  have hm : max devF.d2 (farFam.Lrel / coneFam.Lrel * devC.d2) = 113 / 50 * 0.03956 := by
    norm_num [devC, devF, coneFam, farFam]
  have hm2 : farFam.m2 = 4 / 100 := by norm_num [farFam]
  rw [hm, hm2]
  have := p32_nonneg (sq1_nonneg (8 / 100))
  refine ⟨by positivity, ?_⟩
  calc p32 (sq1 (8 / 100)) * (4 / 100) + 113 / 50 * 0.03956
        ≤ sq1 (8 / 100) * 1.0032 * (4 / 100) + 113 / 50 * 0.03956 := by gcongr; exact p32_s0
    _ ≤ 0.1298 := by norm_num [sq1]

theorem coneK2_le : coneK2 devC devF 0.047685 ≤ 0.0707 := by
  unfold coneK2
  refine max_le ?_ (by norm_num)
  calc p32 (sq1 (sCov devC devF)) * kCovC devC devF ≤ (1.0076633 * 1.00383) * 0.06985 :=
        mul_le_mul p32_sCov kCovC_le.2 kCovC_le.1 (by norm_num)
    _ ≤ 0.0707 := by norm_num

theorem farK2_le : farK2 devC devF ≤ 0.1313 := by
  unfold farK2
  calc p32 (sq1 (sCov devC devF)) * kCovF devC devF ≤ (1.0076633 * 1.00383) * 0.1298 :=
        mul_le_mul p32_sCov kCovF_le.2 kCovF_le.1 (by norm_num)
    _ ≤ 0.1313 := by norm_num

/-! ### `K₃` -/

theorem n3_eq : coneFam.n3 = 4 / 1000 := by norm_num [coneFam]
theorem n3f_eq : farFam.n3 = 4 / 1000 := by norm_num [farFam]

/-- A generic member piece with the slope bounds of the closure. -/
theorem piece_bound {Lx kx Lm len K R P Q Sm sm g3m : ℝ} (hk0 : 0 ≤ kx) (hk : kx ≤ K) (hsm0 : 0 ≤ sm)
    (hsm : sm ≤ Sm) (hR : √(√(sq1 sm)) ≤ R) (hL : 0 ≤ Lx / Lm) (hP : p32 (Lx / Lm) ≤ P)
    (hQ : √(len / Lx) ≤ Q) (hg : 0 ≤ g3m) :
    0 ≤ piece Lx (sCov devC devF) kx Lm (4 / 1000) g3m sm len ∧
      piece Lx (sCov devC devF) kx Lm (4 / 1000) g3m sm len ≤
        1.0076633 ^ 2 * (R * P * (4 / 1000 + g3m) + 3 * (0.08754 + Sm) * K ^ 2 * Q) :=
  ⟨piece_nonneg hL (by linarith [sCov_bounds.1]) (by linarith),
    piece_le sCov_bounds.1 sCov_bounds.2 hsm0 hsm hk0 hk sq1_sCov hR hL hP hQ (by linarith)⟩

theorem coneK3_le : coneK3 devC devF 0.054146 ≤ 0.0718 := by
  unfold coneK3
  rw [n3_eq, n3f_eq]
  have hk0 := kCovC_le.1; have hk := kCovC_le.2
  obtain ⟨a0, a1⟩ := piece_bound (Lx := 50) (Lm := 50) (len := 97) (Q := 1.39284) (P := 1) (g3m := devC.d3)
    hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) (P_one (by norm_num)) (sqrt_le_q (by norm_num) (by norm_num))
    (by norm_num [devC])
  obtain ⟨b0, b1⟩ := piece_bound (Lx := 50) (Lm := 50) (len := 79) (Q := 1.257) (P := 1) (g3m := devC.d3)
    hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) (P_one (by norm_num)) (sqrt_le_q (by norm_num) (by norm_num))
    (by norm_num [devC])
  obtain ⟨c0, c1⟩ := piece_bound (Lx := 50) (Lm := 113) (len := 102) (Q := 1.42829) (P := 50 / 113 * 0.6652)
    (g3m := devF.d3) hk0 hk smf_bounds.1 smf_bounds.2 R_f (by norm_num) P_cf
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devF])
  have a2 := a1.trans (show _ ≤ (0.03203 : ℝ) by norm_num [devC])
  have b2 := b1.trans (show _ ≤ (0.03167 : ℝ) by norm_num [devC])
  have c2 := c1.trans (show _ ≤ (0.01347 : ℝ) by norm_num [devF])
  apply sqrt_le_q (by norm_num)
  have := pow_le_pow_left₀ a0 a2 2
  have := pow_le_pow_left₀ b0 b2 2
  have := pow_le_pow_left₀ c0 c2 2
  linarith

theorem farK3_le : farK3 devC devF ≤ 0.1614 := by
  unfold farK3
  rw [n3_eq, n3f_eq]
  have hk0 := kCovF_le.1; have hk := kCovF_le.2
  obtain ⟨a0, a1⟩ := piece_bound (Lx := 113) (Lm := 50) (len := 97) (Q := 0.92651) (P := 113 / 50 * 1.50334)
    (g3m := devC.d3) hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) P_fc
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨b0, b1⟩ := piece_bound (Lx := 113) (Lm := 50) (len := 79) (Q := 0.83614) (P := 113 / 50 * 1.50334)
    (g3m := devC.d3) hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) P_fc
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨c0, c1⟩ := piece_bound (Lx := 113) (Lm := 113) (len := 226) (Q := 1.41422) (P := 1) (g3m := devF.d3)
    hk0 hk smf_bounds.1 smf_bounds.2 R_f (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devF])
  have a2 := a1.trans (show _ ≤ (0.10482 : ℝ) by norm_num [devC])
  have b2 := b1.trans (show _ ≤ (0.10400 : ℝ) by norm_num [devC])
  have c2 := c1.trans (show _ ≤ (0.04582 : ℝ) by norm_num [devF])
  apply sqrt_le_q (by norm_num)
  have := pow_le_pow_left₀ a0 a2 2
  have := pow_le_pow_left₀ b0 b2 2
  have := pow_le_pow_left₀ c0 c2 2
  linarith

/-! ### Headline numbers -/

theorem coneSlope_le : coneSlope devC devF 0.10151 ≤ 0.1016 :=
  max_le (sCov_bounds.2.trans (by norm_num)) (by norm_num)

theorem farSlope_le : farSlope devC devF ≤ 0.0876 := sCov_bounds.2.trans (by norm_num)

/-- **The H6 closure numbers (v44)**: cone `(0.1016, 0.0707, 0.0718)`, far `(0.0876, 0.1313, 0.1614)`. -/
theorem h6_numbers :
    (coneSlope devC devF 0.10151 ≤ 0.1016 ∧ coneK2 devC devF 0.047685 ≤ 0.0707 ∧
      coneK3 devC devF 0.054146 ≤ 0.0718) ∧
    (farSlope devC devF ≤ 0.0876 ∧ farK2 devC devF ≤ 0.1313 ∧ farK3 devC devF ≤ 0.1614) :=
  ⟨⟨coneSlope_le, coneK2_le, coneK3_le⟩, ⟨farSlope_le, farK2_le, farK3_le⟩⟩

end CWFlow.Hairclip.H6
