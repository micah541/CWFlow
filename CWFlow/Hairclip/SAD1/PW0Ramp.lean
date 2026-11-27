import CWFlow.Hairclip.SAD1.PW0Ytil
import CWFlow.Hairclip.SAD1.NumD1Link

/-!
# D1_PW0 (U7/U8 at level 0): the cutoff part of the divergence form, on the ramp and on `O`

Records `writeup/lean_wp/D1_PW0/`. New file. Chain `C/t2_A/rigor/ramp_rep.py` (`level_terms`, route J, Lemma P
case (iii)) and `outer_L2.py` (`level_classes`, T2) at level 0.

* `CZ_decomp`: `Σ_i CZ_{0,i}(ε, Ξ^{(m)}, A_i, z) = εΞ·baseQ + εω·cutQ` everywhere, with
  `cutQ = (rem₁P₁ + rem₂P₂ + 2R₃A₂)z₀z₁ + (rem₁Q₁ + 4rem₂A₂)z₁²`, `P₁ = 2A₀ + 6A₁ + 28A₂ − 6A₂′`,
  `P₂ = −2A₁ − 14A₂ + 2A₂′`, `Q₁ = −3A₁ − 17A₂ + 2A₂′` (`Ξ₃ = −Ξ + ωR₃`).
* the pointwise class bounds on the ramp (`t = tin s`): pair `(0,1)`, `m ≤ 2` after one integration by parts
  (`−½(εω c₀₁)′ z₀²`, `ramp_q_pt`: table `q₀` plus the `(0,2)` jet class), the `m = 3` monomial (`ramp_m3_pt`, data
  `cls01`), the top pair (`ramp_top_pt`, route J, `topJ`); and on `O` (`out_01_pt`, `out_11_pt`, T2).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 eta eta1 eta2 eta3 Xi1 Xi2 Xi3 XiJ tin tout)
open CWFlow.Hairclip.Step3.SA.D1.Div

/-- `R₃ = −rem₂ + 2ηη′ − 4η′² − 4ηη″ + 6η′η″ + 2ηη‴`, so that `Ξ₃ = −Ξ + ωR₃`. -/
def R3 (s : ℝ) : ℝ :=
  -rem2 s + (2 * eta s * eta1 s - 4 * eta1 s ^ 2 - 4 * eta s * eta2 s + 6 * eta1 s * eta2 s + 2 * eta s * eta3 s)

/-- The cutoff quadratic form at level 0 (coefficient of `εω`). -/
def cutQ (r1 r2 r3 a00 a10 a20 a21 z0 z1 : ℝ) : ℝ :=
  (r1 * (2 * a00 + 6 * a10 + 28 * a20 - 6 * a21) + r2 * (-2 * a10 - 14 * a20 + 2 * a21) + 2 * r3 * a20) * (z0 * z1)
    + (r1 * (-3 * a10 - 17 * a20 + 2 * a21) + r2 * (4 * a20)) * z1 ^ 2

/-- **The base/cutoff decomposition of the level-0 divergence form** (everywhere). -/
theorem CZ_decomp (s : ℝ) (a0 a1 a2 z : ℕ → ℝ) :
    CZ_0_0 (epsF s) (fun m => XiJ m s) a0 z + CZ_0_1 (epsF s) (fun m => XiJ m s) a1 z
        + CZ_0_2 (epsF s) (fun m => XiJ m s) a2 z
      = Th s * baseQ (a0 0) (a0 1) (a0 2) (a1 0) (a1 1) (a2 0) (a2 1) (z 0) (z 1) (z 2)
        + K0 s * cutQ (rem1 s) (rem2 s) (R3 s) (a0 0) (a1 0) (a2 0) (a2 1) (z 0) (z 1) := by
  simp only [CZ_0_0, CZ_0_1, CZ_0_2, XiJ, Xi1, Xi2, Xi3, Th, K0, baseQ, cutQ, R3, rem1, rem2, Cut.wA_eq]
  ring

/-! ### Region identities -/

theorem sR_tin (s : ℝ) : NumD1.sR (tin s) = s := by
  unfold NumD1.sR tin; field_simp; ring
theorem sO_tout (s : ℝ) : NumD1.sO (tout s) = s := by
  unfold NumD1.sO tout; field_simp; ring

theorem tin_mem {s : ℝ} (hs : s ∈ Ioo (Real.log 14) (Real.log 28)) : tin s ∈ Ioo (0 : ℝ) 1 := by
  have h28 := Cut.log28_eq; have hL := Cut.log2_pos
  unfold tin
  exact ⟨div_pos (by linarith [hs.1]) hL, (div_lt_one hL).2 (by linarith [hs.2])⟩
theorem tout_mem {s : ℝ} (hs : s ∈ Ioo (Real.log 350) (Real.log 700)) : tout s ∈ Ioo (0 : ℝ) 1 := by
  have h7 := Cut.log700_eq; have hL := Cut.log2_pos
  unfold tout
  exact ⟨div_pos (by linarith [hs.1]) hL, (div_lt_one hL).2 (by linarith [hs.2])⟩

/-- On the open ramp: the cutoff quantities in the basis `DR` at `t = tin s`. -/
theorem ramp_basis {s : ℝ} (hs : s ∈ Ioo (Real.log 14) (Real.log 28)) :
    rem1 s = NumD1.DR_1_0 (tin s) ∧ rem2 s = NumD1.DR_2_0 (tin s) ∧ R3 s = NumD1.DR_3_0 (tin s) ∧
      (2 * eta1 s ^ 2 + 2 * eta s * eta2 s) - rem1 s = NumD1.DR_1_1 (tin s) ∧
      (-4 * eta1 s ^ 2 - 4 * eta s * eta2 s + 6 * eta1 s * eta2 s + 2 * eta s * eta3 s) - rem2 s
        = NumD1.DR_2_1 (tin s) ∧
      rem2 s - 8 * rem1 s = NumD1.rhoR (tin s) ∧ eta s = LemmaO.sPoly (tin s) := by
  have ht := tin_mem hs
  have hI : tin s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have e := sR_tin s
  have h1 := NumD1.DR_1_0_eq hI; have h2 := NumD1.DR_2_0_eq hI; have h3 := NumD1.DR_3_0_eq ht
  have h11 := NumD1.DR_1_1_eq hI; have h21 := NumD1.DR_2_1_eq ht; have hr := NumD1.rhoR_eq hI
  have he := (NumD1.eta_sR hI).1
  rw [e] at h1 h2 h3 h11 h21 hr he
  refine ⟨h1.symm, h2.symm, ?_, h11.symm, h21.symm, ?_, he⟩
  · rw [h3]; unfold R3 rem1 rem2; ring
  · rw [hr]; unfold rem1 rem2; ring

/-- On the open outer annulus: the cutoff quantities in the basis `DO` at `t = tout s`. -/
theorem out_basis {s : ℝ} (hs : s ∈ Ioo (Real.log 350) (Real.log 700)) :
    rem1 s = NumD1.DO_1_0 (tout s) ∧ rem2 s = NumD1.DO_2_0 (tout s) ∧ R3 s = NumD1.DO_3_0 (tout s) ∧
      rem2 s - 8 * rem1 s = NumD1.rhoO (tout s) := by
  have ht := tout_mem hs
  have hI : tout s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have e := sO_tout s
  have h1 := NumD1.DO_1_0_eq hI; have h2 := NumD1.DO_2_0_eq hI; have h3 := NumD1.DO_3_0_eq ht
  have hr := NumD1.rhoO_eq hI
  rw [e] at h1 h2 h3 hr
  refine ⟨h1.symm, h2.symm, ?_, ?_⟩
  · rw [h3]; unfold R3 rem1 rem2; ring
  · rw [hr]; unfold rem1 rem2; ring

/-- On the core `[ln 28, ln 350]` the cutoff part vanishes. -/
theorem core_cut {s : ℝ} (h1 : Real.log 28 ≤ s) (h2 : s ≤ Real.log 350) :
    rem1 s = 0 ∧ rem2 s = 0 ∧ R3 s = 0 := by
  obtain ⟨e0, e1, e2, -⟩ := Cut.rem_core h1 h2
  have a := Cut.tin_ge_one h1; have b := Cut.tout_le_zero h2
  have e3 : eta3 s = 0 := by
    have s3a : Cut.sstep3 (tin s) = 0 := by
      simp [Cut.sstep3, Set.indicator_of_notMem (fun hm : tin s ∈ Ioo (0 : ℝ) 1 => absurd hm.2 (not_lt.2 a))]
    have s3b : Cut.sstep3 (tout s) = 0 := by
      simp [Cut.sstep3, Set.indicator_of_notMem (fun hm : tout s ∈ Ioo (0 : ℝ) 1 => absurd hm.1 (not_lt.2 b))]
    simp only [eta3, s3a, s3b, Cut.sstep1_ge_one a, Cut.sstep2_ge_one a, Cut.sstep1_le_zero b,
      Cut.sstep2_le_zero b]; ring
  refine ⟨by simp [rem1, e1], by simp [rem2, e1, e2], by simp [R3, rem2, e1, e2, e3]⟩

/-- `εω = epsOmY(e^s)` and `t(e^s) = tin s`. -/
theorem K0_eq (s : ℝ) : K0 s = NumD1.epsOmY (Real.exp s) := by
  unfold K0 NumD1.epsOmY epsF om
  rw [show -(4 * s) = -4 * s by ring, Real.exp_neg, show Real.exp (-4 * s) = (Real.exp s ^ 4)⁻¹ by
    rw [← Real.exp_nat_mul]; rw [← Real.exp_neg]; congr 1; push_cast; ring]
  field_simp
theorem tOfR_exp (s : ℝ) : NumD1.tOfR (Real.exp s) = tin s := by
  unfold NumD1.tOfR tin; rw [Real.log_div (Real.exp_pos s).ne' (by norm_num), Real.log_exp]
theorem yO_tout (s : ℝ) : NumD1.yO (tout s) = Real.exp s := by
  rw [NumD1.yO_eq_exp, sO_tout]

/-! ### Pointwise class bounds (pure real) -/

theorem tri2 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y := (abs_add_le _ _).trans (add_le_add hx hy)
theorem trisub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y := (abs_sub _ _).trans (add_le_add hx hy)
theorem trim {c x X : ℝ} (hx : |x| ≤ X) : |c * x| ≤ |c| * X := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- The ramp-cut box values. -/
abbrev rA00 : ℝ := Ab00 FaR FbR (1 / 20)
abbrev rA01 : ℝ := Ab01 FaR FbR (9 / 10) (1 / 20)
abbrev rA10 : ℝ := Ab10 FaR FbR (9 / 10) (1 / 20)
abbrev rA11 : ℝ := Ab11 FaR FbR (9 / 10) (1 / 20)
abbrev rA20 : ℝ := Ab20 FaR
abbrev rA21 : ℝ := Ab21 FaR (9 / 10)
abbrev rA22 : ℝ := Ab22 FaR (9 / 10) (1 / 20)

theorem P1_le {a00 a10 a20 a21 : ℝ} (h00 : |a00| ≤ rA00) (h10 : |a10| ≤ rA10) (h20 : |a20| ≤ rA20)
    (h21 : |a21| ≤ rA21) : |2 * a00 + 6 * a10 + 28 * a20 - 6 * a21| ≤ p1R := by
  have := trisub (tri2 (tri2 (trim (c := 2) h00) (trim (c := 6) h10)) (trim (c := 28) h20)) (trim (c := 6) h21)
  refine this.trans (le_of_eq ?_); unfold p1R; norm_num
theorem P2_le {a10 a20 a21 : ℝ} (h10 : |a10| ≤ rA10) (h20 : |a20| ≤ rA20) (h21 : |a21| ≤ rA21) :
    |-2 * a10 - 14 * a20 + 2 * a21| ≤ p2R := by
  have := tri2 (trisub (trim (c := -2) h10) (trim (c := 14) h20)) (trim (c := 2) h21)
  refine this.trans (le_of_eq ?_); unfold p2R; norm_num
theorem P1d_le {a01 a11 a21 a22 z2 : ℝ} (h01 : |a01| ≤ rA01) (h11 : |a11| ≤ rA11 + At11 FbR * |z2|)
    (h21 : |a21| ≤ rA21) (h22 : |a22| ≤ rA22 + At22 FaR * |z2|) :
    |2 * a01 + 6 * a11 + 28 * a21 - 6 * a22| ≤ p1R' + jR1 * |z2| := by
  have := trisub (tri2 (tri2 (trim (c := 2) h01) (trim (c := 6) h11)) (trim (c := 28) h21)) (trim (c := 6) h22)
  refine this.trans (le_of_eq ?_); unfold p1R' jR1; norm_num; ring
theorem P2d_le {a11 a21 a22 z2 : ℝ} (h11 : |a11| ≤ rA11 + At11 FbR * |z2|) (h21 : |a21| ≤ rA21)
    (h22 : |a22| ≤ rA22 + At22 FaR * |z2|) :
    |-2 * a11 - 14 * a21 + 2 * a22| ≤ p2R' + jR2 * |z2| := by
  have := tri2 (trisub (trim (c := -2) h11) (trim (c := 14) h21)) (trim (c := 2) h22)
  refine this.trans (le_of_eq ?_); unfold p2R' jR2; norm_num; ring

theorem nonneg_lits : 0 ≤ p1R ∧ 0 ≤ p2R ∧ 0 ≤ jR1 ∧ 0 ≤ jR2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  norm_num [p1R, p2R, jR1, jR2, Ab00, Ab10, Ab20, Ab21, At11, At22, FaR, FbR, pExp]

/-- **Ramp, pair (0,1), `m ≤ 2`, after one integration by parts**: `−½(εω c₀₁)′ z₀² ≤ εω(prof q₀ z₀² + prof y |z₀||z₂|)`. -/
theorem ramp_q_pt {t K a00 a01 a10 a11 a20 a21 a22 z0 z2 : ℝ} (hK : 0 ≤ K)
    (h00 : |a00| ≤ rA00) (h01 : |a01| ≤ rA01) (h10 : |a10| ≤ rA10) (h11 : |a11| ≤ rA11 + At11 FbR * |z2|)
    (h20 : |a20| ≤ rA20) (h21 : |a21| ≤ rA21) (h22 : |a22| ≤ rA22 + At22 FaR * |z2|) (hz0 : |z0| ≤ 1 / 50) :
    -(1 / 2) * (K * (NumD1.DR_1_1 t * (2 * a00 + 6 * a10 + 28 * a20 - 6 * a21)
        - 4 * NumD1.DR_1_0 t * (2 * a00 + 6 * a10 + 28 * a20 - 6 * a21)
        + NumD1.DR_1_0 t * (2 * a01 + 6 * a11 + 28 * a21 - 6 * a22)
        + NumD1.DR_2_1 t * (-2 * a10 - 14 * a20 + 2 * a21) - 4 * NumD1.DR_2_0 t * (-2 * a10 - 14 * a20 + 2 * a21)
        + NumD1.DR_2_0 t * (-2 * a11 - 14 * a21 + 2 * a22))) * z0 ^ 2
      ≤ K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 t * z0 ^ 2
        + K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t * (|z0| * |z2|) := by
  set P1 := 2 * a00 + 6 * a10 + 28 * a20 - 6 * a21
  set P2 := -2 * a10 - 14 * a20 + 2 * a21
  set P1d := 2 * a01 + 6 * a11 + 28 * a21 - 6 * a22
  set P2d := -2 * a11 - 14 * a21 + 2 * a22
  have e1 := P1_le h00 h10 h20 h21; have e2 := P2_le h10 h20 h21
  have e3 := P1d_le h01 h11 h21 h22; have e4 := P2d_le h11 h21 h22
  obtain ⟨n1, n2, n3, n4⟩ := nonneg_lits
  set A := |NumD1.DR_1_0 t|; set B := |NumD1.DR_1_1 t|; set C := |NumD1.DR_2_0 t|; set E := |NumD1.DR_2_1 t|
  set Z := |z2|
  have hA : 0 ≤ A := abs_nonneg _; have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 ≤ C := abs_nonneg _; have hE : 0 ≤ E := abs_nonneg _; have hZ : 0 ≤ Z := abs_nonneg _
  -- the inner sum
  have hin : |NumD1.DR_1_1 t * P1 - 4 * NumD1.DR_1_0 t * P1 + NumD1.DR_1_0 t * P1d + NumD1.DR_2_1 t * P2
      - 4 * NumD1.DR_2_0 t * P2 + NumD1.DR_2_0 t * P2d|
      ≤ B * p1R + 4 * A * p1R + A * (p1R' + jR1 * Z) + E * p2R + 4 * C * p2R + C * (p2R' + jR2 * Z) := by
    have k1 : |NumD1.DR_1_1 t * P1| ≤ B * p1R := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left e1 hB
    have k2 : |4 * NumD1.DR_1_0 t * P1| ≤ 4 * A * p1R := by
      rw [abs_mul, abs_mul]; norm_num; exact mul_le_mul_of_nonneg_left e1 (by positivity)
    have k3 : |NumD1.DR_1_0 t * P1d| ≤ A * (p1R' + jR1 * Z) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left e3 hA
    have k4 : |NumD1.DR_2_1 t * P2| ≤ E * p2R := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 hE
    have k5 : |4 * NumD1.DR_2_0 t * P2| ≤ 4 * C * p2R := by
      rw [abs_mul, abs_mul]; norm_num; exact mul_le_mul_of_nonneg_left e2 (by positivity)
    have k6 : |NumD1.DR_2_0 t * P2d| ≤ C * (p2R' + jR2 * Z) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left e4 hC
    exact tri2 (trisub (tri2 (tri2 (trisub k1 k2) k3) k4) k5) k6
  -- the literals
  have L10 := lit_q10; have L11 := lit_q11; have L20 := lit_q20; have L21 := lit_q21
  have Y10 := lit_y10; have Y20 := lit_y20
  have hprof : NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 t
      = 9.2443638484606e1 * A + (1.796900133333e1 * B + (4.0544867712298e1 * C + (8.3202926016671e0 * E + 0))) := by
    simp [NumD1.prof, NumD1.c_F2_ramp_0_q_0_0, NumD1.DR, A, B, C, E]
  have hprofy : NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t
      = 2.0844323071653e-2 * A + (6.9481076905511e-3 * C + 0) := by
    simp [NumD1.prof, NumD1.c_F2_ramp_0_cls02_young_0, NumD1.DR, A, C]
  have hhalf : (1 / 2) * (B * p1R + 4 * A * p1R + A * (p1R' + jR1 * Z) + E * p2R + 4 * C * p2R + C * (p2R' + jR2 * Z))
      ≤ NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 t
        + 50 * Z * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t := by
    rw [hprof, hprofy]
    have a1 := mul_le_mul_of_nonneg_left L10 hA; have a2 := mul_le_mul_of_nonneg_left L11 hB
    have a3 := mul_le_mul_of_nonneg_left L20 hC; have a4 := mul_le_mul_of_nonneg_left L21 hE
    have Y10' : jR1 / 2 ≤ 50 * 2.0844323071653e-2 := by linarith
    have Y20' : jR2 / 2 ≤ 50 * 6.9481076905511e-3 := by linarith
    have a5 := mul_le_mul_of_nonneg_left Y10' (mul_nonneg hA hZ)
    have a6 := mul_le_mul_of_nonneg_left Y20' (mul_nonneg hC hZ)
    have e : (1 / 2) * (B * p1R + 4 * A * p1R + A * (p1R' + jR1 * Z) + E * p2R + 4 * C * p2R + C * (p2R' + jR2 * Z))
        = A * ((4 * p1R + p1R') / 2) + B * (p1R / 2) + C * ((4 * p2R + p2R') / 2) + E * (p2R / 2)
          + A * Z * (jR1 / 2) + C * Z * (jR2 / 2) := by ring
    have e2 : 9.2443638484606e1 * A + (1.796900133333e1 * B + (4.0544867712298e1 * C + (8.3202926016671e0 * E + 0)))
        + 50 * Z * (2.0844323071653e-2 * A + (6.9481076905511e-3 * C + 0))
        = A * 9.2443638484606e1 + B * 1.796900133333e1 + C * 4.0544867712298e1 + E * 8.3202926016671e0
          + A * Z * (50 * 2.0844323071653e-2) + C * Z * (50 * 6.9481076905511e-3) := by ring
    rw [e, e2]
    linarith
  have hz : 50 * Z * z0 ^ 2 ≤ |z0| * Z := by
    have : z0 ^ 2 = |z0| * |z0| := by rw [← sq_abs]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hz0 (mul_nonneg (abs_nonneg z0) hZ)
    calc 50 * Z * (|z0| * |z0|) = 50 * (|z0| * Z * |z0|) := by ring
      _ ≤ 50 * (|z0| * Z * (1 / 50)) := by linarith
      _ = |z0| * Z := by ring
  set W := NumD1.DR_1_1 t * P1 - 4 * NumD1.DR_1_0 t * P1 + NumD1.DR_1_0 t * P1d + NumD1.DR_2_1 t * P2
      - 4 * NumD1.DR_2_0 t * P2 + NumD1.DR_2_0 t * P2d
  have hW : -(1 / 2) * (K * W) ≤ K * ((1 / 2) * |W|) := by
    calc -(1 / 2) * (K * W) = K * (-(1 / 2) * W) := by ring
      _ ≤ K * ((1 / 2) * |W|) := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le W]) hK
  have hW2 : (1 / 2) * |W| ≤ NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 t
      + 50 * Z * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t := by
    have := mul_le_mul_of_nonneg_left hin (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
  have hy0 : 0 ≤ NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t := by
    rw [hprofy]; positivity
  have q0 := sq_nonneg z0
  calc -(1 / 2) * (K * W) * z0 ^ 2 ≤ K * ((1 / 2) * |W|) * z0 ^ 2 := mul_le_mul_of_nonneg_right hW q0
    _ ≤ K * (NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 t
          + 50 * Z * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t) * z0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW2 hK) q0
    _ = K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 t * z0 ^ 2
          + K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t * (50 * Z * z0 ^ 2) := by ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hz (mul_nonneg hK hy0)
        linarith

/-- **Ramp, the `m = 3` monomial of pair (0,1)** (data, class `cls01`). -/
theorem ramp_m3_pt {t K a20 : ℝ} (hK : 0 ≤ K) (h20 : |a20| ≤ rA20) :
    |K * (2 * NumD1.DR_3_0 t * a20)| ≤ K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls01_data_0_0 t := by
  have hp : NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls01_data_0_0 t = 2.0000000555571e0 * |NumD1.DR_3_0 t| + 0 := by
    simp [NumD1.prof, NumD1.c_F2_ramp_0_cls01_data_0_0, NumD1.DR]
  rw [hp, abs_mul, abs_of_nonneg hK]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have L := lit_c30
  rw [abs_mul, abs_mul]; norm_num
  have := mul_le_mul_of_nonneg_left h20 (abs_nonneg (NumD1.DR_3_0 t))
  nlinarith [abs_nonneg (NumD1.DR_3_0 t)]

/-- **Ramp, the top pair (1,1)** (route J, table `topJ`). -/
theorem ramp_top_pt {t K a10 a20 a21 : ℝ} (hK : 0 ≤ K) (h10 : |a10| ≤ rA10) (h20 : |a20| ≤ rA20)
    (h21 : |a21| ≤ rA21) :
    |K * (NumD1.DR_1_0 t * (-3 * a10 - 17 * a20 + 2 * a21) + NumD1.DR_2_0 t * (4 * a20))|
      ≤ K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_topJ_1 t := by
  have hp : NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_topJ_1 t
      = 2.0782212067559e1 * |NumD1.DR_1_0 t| + (4.0000001111142e0 * |NumD1.DR_2_0 t| + 0) := by
    simp [NumD1.prof, NumD1.c_F2_ramp_0_topJ_1, NumD1.DR]
  rw [hp, abs_mul, abs_of_nonneg hK]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have q1 : |-3 * a10 - 17 * a20 + 2 * a21| ≤ topR1 := by
    have := tri2 (trisub (trim (c := -3) h10) (trim (c := 17) h20)) (trim (c := 2) h21)
    refine this.trans (le_of_eq ?_); unfold topR1; norm_num
  have q2 : |4 * a20| ≤ topR2 := by
    have := trim (c := 4) h20; refine this.trans (le_of_eq ?_); unfold topR2; norm_num
  have L1 := lit_t10; have L2 := lit_t20
  have k1 : |NumD1.DR_1_0 t * (-3 * a10 - 17 * a20 + 2 * a21)| ≤ |NumD1.DR_1_0 t| * 2.0782212067559e1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (q1.trans L1) (abs_nonneg _)
  have k2 : |NumD1.DR_2_0 t * (4 * a20)| ≤ |NumD1.DR_2_0 t| * 4.0000001111142e0 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (q2.trans L2) (abs_nonneg _)
  have := tri2 k1 k2
  linarith

/-- **Outer, pair (0,1)** (T2, `cls01`): the full cutoff coefficient of `z₀z₁` on `O`. -/
theorem out_01_pt {t a00 a10 a20 a21 : ℝ}
    (h00 : |a00| ≤ Ab00 FaO FbO (81 / 500)) (h10 : |a10| ≤ Ab10 FaO FbO 1 (81 / 500)) (h20 : |a20| ≤ Ab20 FaO)
    (h21 : |a21| ≤ Ab21 FaO 1) :
    |NumD1.DO_1_0 t * (2 * a00 + 6 * a10 + 28 * a20 - 6 * a21) + NumD1.DO_2_0 t * (-2 * a10 - 14 * a20 + 2 * a21)
        + 2 * NumD1.DO_3_0 t * a20| ≤ NumD1.prof NumD1.DO NumD1.c_F4_outer_0_cls01_sup_w t := by
  have hp : NumD1.prof NumD1.DO NumD1.c_F4_outer_0_cls01_sup_w t = 4.5860399210716e1 * |NumD1.DO_1_0 t|
      + (1.9895548012001e1 * |NumD1.DO_2_0 t| + (2.0000055804891e0 * |NumD1.DO_3_0 t| + 0)) := by
    simp [NumD1.prof, NumD1.c_F4_outer_0_cls01_sup_w, NumD1.DO]
  rw [hp]
  have q1 : |2 * a00 + 6 * a10 + 28 * a20 - 6 * a21| ≤ o01_1 := by
    have := trisub (tri2 (tri2 (trim (c := 2) h00) (trim (c := 6) h10)) (trim (c := 28) h20)) (trim (c := 6) h21)
    refine this.trans (le_of_eq ?_); unfold o01_1; norm_num
  have q2 : |-2 * a10 - 14 * a20 + 2 * a21| ≤ o01_2 := by
    have := tri2 (trisub (trim (c := -2) h10) (trim (c := 14) h20)) (trim (c := 2) h21)
    refine this.trans (le_of_eq ?_); unfold o01_2; norm_num
  have q3 : |2 * a20| ≤ 2 * Ab20 FaO := by have := trim (c := 2) h20; norm_num at this ⊢; linarith
  have L1 := lit_o10; have L2 := lit_o20; have L3 := lit_o30
  have k1 : |NumD1.DO_1_0 t * (2 * a00 + 6 * a10 + 28 * a20 - 6 * a21)| ≤ |NumD1.DO_1_0 t| * 4.5860399210716e1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (q1.trans L1) (abs_nonneg _)
  have k2 : |NumD1.DO_2_0 t * (-2 * a10 - 14 * a20 + 2 * a21)| ≤ |NumD1.DO_2_0 t| * 1.9895548012001e1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (q2.trans L2) (abs_nonneg _)
  have k3 : |2 * NumD1.DO_3_0 t * a20| ≤ |NumD1.DO_3_0 t| * 2.0000055804891e0 := by
    rw [show 2 * NumD1.DO_3_0 t * a20 = NumD1.DO_3_0 t * (2 * a20) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (q3.trans L3) (abs_nonneg _)
  have := tri2 (tri2 k1 k2) k3
  linarith

/-- **Outer, pair (1,1)** (T2, `cls11`). -/
theorem out_11_pt {t a10 a20 a21 : ℝ} (h10 : |a10| ≤ Ab10 FaO FbO 1 (81 / 500)) (h20 : |a20| ≤ Ab20 FaO)
    (h21 : |a21| ≤ Ab21 FaO 1) :
    |NumD1.DO_1_0 t * (-3 * a10 - 17 * a20 + 2 * a21) + NumD1.DO_2_0 t * (4 * a20)|
      ≤ NumD1.prof NumD1.DO NumD1.c_F4_outer_0_cls11_sup_w t := by
  have hp : NumD1.prof NumD1.DO NumD1.c_F4_outer_0_cls11_sup_w t
      = 2.4804226718675e1 * |NumD1.DO_1_0 t| + (4.0000111609782e0 * |NumD1.DO_2_0 t| + 0) := by
    simp [NumD1.prof, NumD1.c_F4_outer_0_cls11_sup_w, NumD1.DO]
  rw [hp]
  have q1 : |-3 * a10 - 17 * a20 + 2 * a21| ≤ o11_1 := by
    have := tri2 (trisub (trim (c := -3) h10) (trim (c := 17) h20)) (trim (c := 2) h21)
    refine this.trans (le_of_eq ?_); unfold o11_1; norm_num
  have q2 : |4 * a20| ≤ o11_2 := by
    have := trim (c := 4) h20; refine this.trans (le_of_eq ?_); unfold o11_2; norm_num
  have L1 := lit_p10; have L2 := lit_p20
  have k1 : |NumD1.DO_1_0 t * (-3 * a10 - 17 * a20 + 2 * a21)| ≤ |NumD1.DO_1_0 t| * 2.4804226718675e1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (q1.trans L1) (abs_nonneg _)
  have k2 : |NumD1.DO_2_0 t * (4 * a20)| ≤ |NumD1.DO_2_0 t| * 4.0000111609782e0 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (q2.trans L2) (abs_nonneg _)
  have := tri2 k1 k2
  linarith

/-- **Ramp Young for the `(0,2)` jet class**: `εω·prof_y·|z₀||z₂| ≤ δa_r·εωS²z₂² + K_y·Fy·z₀²`. -/
theorem ramp_young_pt {t K z0 z2 : ℝ} (ht : 0 ≤ t) (hK : 0 < K) :
    K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t * (|z0| * |z2|)
      ≤ Asm0.delta02 * Asm0.aminR * (K * LemmaO.sPoly t ^ 2) * z2 ^ 2
        + Asm0.Ky * ((NumD1.prof NumD1.D3R NumD1.c_F2_ramp_0_cls02_young_0 t
          / (10 - 15 * t + 6 * t ^ 2)) ^ 2 * K) * z0 ^ 2 := by
  have hq := Asm0.quad_pos t
  set R := NumD1.prof NumD1.D3R NumD1.c_F2_ramp_0_cls02_young_0 t / (10 - 15 * t + 6 * t ^ 2)
  have hl : ∀ c ∈ NumD1.c_F2_ramp_0_cls02_young_0, (c.1 = 1 ∧ c.2.1 = 0) ∨ (c.1 = 2 ∧ c.2.1 = 0) := by
    intro c hc; simp [NumD1.c_F2_ramp_0_cls02_young_0] at hc; rcases hc with h | h <;> simp [h]
  have hpe := NumD1.prof_DR_eq hl ht
  have hS : LemmaO.sPoly t = t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := NumD1.sPoly_eq t
  have hprof : NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls02_young_0 t = LemmaO.sPoly t * R := by
    rw [hpe, hS]; unfold R; rw [mul_assoc, mul_div_cancel₀ _ hq.ne']
  have hS0 : 0 ≤ LemmaO.sPoly t := by rw [hS]; positivity
  have hd : 0 < Asm0.delta02 * Asm0.aminR * K := by unfold Asm0.delta02 Asm0.aminR; positivity
  have hy := young_abs (w := K * R) (x := z0) (y := LemmaO.sPoly t * z2) hd
  rw [abs_mul (LemmaO.sPoly t), abs_of_nonneg hS0] at hy
  rw [hprof]
  have e1 : K * (LemmaO.sPoly t * R) * (|z0| * |z2|) = K * R * (|z0| * (LemmaO.sPoly t * |z2|)) := by ring
  have e2 : (K * R) ^ 2 / (4 * (Asm0.delta02 * Asm0.aminR * K)) = Asm0.Ky * (R ^ 2 * K) := by
    unfold Asm0.Ky; field_simp; try ring
  rw [e1]
  refine hy.trans (le_of_eq ?_)
  rw [e2]; try ring

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.CZ_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CZ_decomp
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.ramp_q_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ramp_q_pt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.ramp_young_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ramp_young_pt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.out_01_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms out_01_pt

end CWFlow.Hairclip.Step3.SA.D1.PW0
