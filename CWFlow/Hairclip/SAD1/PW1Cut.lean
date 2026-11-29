import CWFlow.Hairclip.SAD1.PW1CutPt
import CWFlow.Hairclip.SAD1.PW1CutYoung
import CWFlow.Hairclip.SAD1.PW1Coef

/-!
# D1_L1 (unit D): **`CutRampSpec`** — the inner-ramp cutoff terms at level 1

Records `writeup/lean_wp/D1_L1/` (`LOG_D.md`). New file. Chain `ramp_rep.level_terms` (route J, Lemma P case (iii),
`PM3_DIRECT`) at `j = 1`, `assembly_rep.py:133–206`:

* `Gr1`, `Grd1`: the ramp coefficient `εω(rem₁P₁ + rem₂P₂)` of pair (1,2), `m ≤ 2`, and its derivative in the basis `DR`
  (`Gr1_hasDerivAt`); it vanishes at `ln 14`, `ln 28` (`Gr1_ends`): one integration by parts (`PW0.ibp_half`) gives
  `−½∫Grd1 z₁²`, no point term;
* `cQ1_int_ramp`: `cQ1` is interval integrable on the ramp (`εωR₃ = ε(Ξ₃ + Ξ)`, `Cut.Xi3_mul_intervalIntegrable`);
* `cutRampSpec_holds : CutRampSpec` — with `ramp1_pt` (pointwise, `NumD1Comps` literals) and `ramp1_young_pt`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout)
open PW0 (Th K0 cz ca dz da K0_nonneg K0_eq tOfR_exp ramp_basis ramp_sub ramp_not_brk lo_lt_l28 l28_lt_hi
  hasDerivAt_K0 continuous_K0 exp_mem_Icc box_mono U_le zbox tin_mem Th_ramp ibp_half epsF_pos om_pos)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

def P1c (B : BSData) (τ s : ℝ) : ℝ := 2 * aJ B τ 0 0 s - 2 * aJ B τ 1 0 s + 2 * aJ B τ 1 1 s + 4 * aJ B τ 2 0 s
def P2c (B : BSData) (τ s : ℝ) : ℝ := -2 * aJ B τ 1 0 s - 6 * aJ B τ 2 0 s
def P1cd (B : BSData) (τ s : ℝ) : ℝ := 2 * aJ B τ 0 1 s - 2 * aJ B τ 1 1 s + 2 * aJ B τ 1 2 s + 4 * aJ B τ 2 1 s
def P2cd (B : BSData) (τ s : ℝ) : ℝ := -2 * aJ B τ 1 1 s - 6 * aJ B τ 2 1 s

def Gr1 (B : BSData) (τ s : ℝ) : ℝ := K0 s * (rem1 s * P1c B τ s + rem2 s * P2c B τ s)
def Grd1 (B : BSData) (τ s : ℝ) : ℝ :=
  K0 s * (NumD1.DR_1_1 (tin s) * P1c B τ s - 4 * NumD1.DR_1_0 (tin s) * P1c B τ s
    + NumD1.DR_1_0 (tin s) * P1cd B τ s + NumD1.DR_2_1 (tin s) * P2c B τ s
    - 4 * NumD1.DR_2_0 (tin s) * P2c B τ s + NumD1.DR_2_0 (tin s) * P2cd B τ s)

theorem continuous_rem1 : Continuous rem1 := by
  unfold rem1; exact (continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta1
theorem continuous_rem2 : Continuous rem2 := by
  unfold rem2
  exact (((continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta1).add
    (continuous_const.mul (Cut.continuous_eta1.pow 2))).add ((continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta2)
theorem continuous_tin : Continuous tin := by unfold tin; fun_prop

theorem Gr1_ends (B : BSData) (τ : ℝ) : Gr1 B τ lo = 0 ∧ Gr1 B τ l28 = 0 := by
  obtain ⟨e0, e1, e2⟩ := Cut.eta_14
  have h1 : NumD1.DR_1_0 1 = Cut.rem1 (NumD1.sR 1) := NumD1.DR_1_0_eq ⟨zero_le_one, le_rfl⟩
  have h2 : NumD1.DR_2_0 1 = Cut.rem2 (NumD1.sR 1) := NumD1.DR_2_0_eq ⟨zero_le_one, le_rfl⟩
  have hs : NumD1.sR 1 = Real.log 28 := by unfold NumD1.sR; rw [Cut.log28_eq]; ring
  rw [hs] at h1 h2
  have v1 : NumD1.DR_1_0 1 = 0 := by unfold NumD1.DR_1_0; norm_num
  have v2 : NumD1.DR_2_0 1 = 0 := by unfold NumD1.DR_2_0; norm_num
  refine ⟨?_, ?_⟩
  · simp [Gr1, rem1, rem2, e0, e1, e2]
  · simp [Gr1, ← h1, ← h2, v1, v2]

/-- `εωR₃ = ε(Ξ₃ + Ξ)`. -/
theorem K0_R3 (s : ℝ) : K0 s * PW0.R3 s = epsF s * (Cut.Xi3 s + wA s) := by
  simp only [K0, PW0.R3, Cut.Xi3, Cut.Xi2, Cut.wA_eq, rem2]; ring

/-- The ramp weight functions along `y = e^s` (everywhere). -/
theorem Ftop1_exp (s : ℝ) : Asm1.Ftop1 (Real.exp s) = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_topJ_1 (tin s) := by
  simp only [Asm1.Ftop1, tOfR_exp, K0_eq]; ring
theorem F12_exp (s : ℝ) :
    Asm1.F12 (Real.exp s) = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls12_data_1_1 (tin s) := by
  simp only [Asm1.F12, tOfR_exp, K0_eq]; ring
theorem Fy13_exp (s : ℝ) :
    Asm1.Fy13 (Real.exp s) = (NumD1.prof NumD1.D3R NumD1.c_F2_ramp_1_cls13_young_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := by
  simp only [Asm1.Fy13, tOfR_exp, K0_eq]

theorem cont_profR (l : NumD1.Comps) : Continuous fun s => NumD1.prof NumD1.DR l (tin s) :=
  (Asm0.prof_cont Asm0.DR_cont l).comp continuous_tin

theorem cont_Fy13 : Continuous fun s => Asm1.Fy13 (Real.exp s) := by
  have e : (fun s => Asm1.Fy13 (Real.exp s)) = fun s => (NumD1.prof NumD1.D3R NumD1.c_F2_ramp_1_cls13_young_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := funext Fy13_exp
  rw [e]
  have hp := (Asm0.prof_cont Asm0.D3R_cont NumD1.c_F2_ramp_1_cls13_young_1).comp continuous_tin
  have hq : Continuous fun s => 10 - 15 * tin s + 6 * tin s ^ 2 := by
    have := continuous_tin; fun_prop
  exact ((hp.div hq fun s => (Asm0.quad_pos (tin s)).ne').pow 2).mul continuous_K0

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem Gr1_hasDerivAt {s : ℝ} (hs : s ∈ Ioo lo l28) : HasDerivAt (Gr1 B τ) (Grd1 B τ s) s := by
  have hs' := ramp_sub hs
  obtain ⟨b1, b2, -, b11, b21, -, -⟩ := ramp_basis hs
  have d00 := da h hlt hτ 0 0 hs'; have d10 := da h hlt hτ 1 0 hs'; have d11 := da h hlt hτ 1 1 hs'
  have d20 := da h hlt hτ 2 0 hs'
  have hP1 : HasDerivAt (P1c B τ) (P1cd B τ s) s := by
    have := (((d00.const_mul 2).sub (d10.const_mul 2)).add (d11.const_mul 2)).add (d20.const_mul 4)
    exact this.congr_deriv (by simp only [P1cd]; try ring)
  have hP2 : HasDerivAt (P2c B τ) (P2cd B τ s) s := by
    have := ((d10.const_mul (-2)).sub (d20.const_mul 6))
    exact this.congr_deriv (by simp only [P2cd]; try ring)
  have hr1 := NumD1.hasDerivAt_rem1 s
  have hr2 := NumD1.hasDerivAt_rem2 (ramp_not_brk hs)
  have := (hasDerivAt_K0 s).mul ((hr1.mul hP1).add (hr2.mul hP2))
  refine this.congr_deriv ?_
  simp only [Grd1, Pi.add_apply, Pi.mul_apply]
  rw [← b11, ← b21, ← b1, ← b2]
  ring

theorem Gr1_cont : ContinuousOn (Gr1 B τ) (Icc lo l28) := by
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl l28_lt_hi.le
  have := (ca h hlt hτ 0 0).mono hsub; have := (ca h hlt hτ 1 0).mono hsub
  have := (ca h hlt hτ 1 1).mono hsub; have := (ca h hlt hτ 2 0).mono hsub
  have := continuous_K0.continuousOn (s := Icc lo l28)
  have := continuous_rem1.continuousOn (s := Icc lo l28); have := continuous_rem2.continuousOn (s := Icc lo l28)
  unfold Gr1 P1c P2c
  fun_prop

theorem Grd1_cont : ContinuousOn (Grd1 B τ) (Icc lo l28) := by
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl l28_lt_hi.le
  have := (ca h hlt hτ 0 0).mono hsub; have := (ca h hlt hτ 1 0).mono hsub
  have := (ca h hlt hτ 1 1).mono hsub; have := (ca h hlt hτ 2 0).mono hsub
  have := (ca h hlt hτ 0 1).mono hsub; have := (ca h hlt hτ 1 2).mono hsub
  have := (ca h hlt hτ 2 1).mono hsub
  have := continuous_K0.continuousOn (s := Icc lo l28)
  have := ((by unfold NumD1.DR_1_0; fun_prop : Continuous NumD1.DR_1_0).comp continuous_tin).continuousOn
    (s := Icc lo l28)
  have := ((by unfold NumD1.DR_1_1; fun_prop : Continuous NumD1.DR_1_1).comp continuous_tin).continuousOn
    (s := Icc lo l28)
  have := ((by unfold NumD1.DR_2_0; fun_prop : Continuous NumD1.DR_2_0).comp continuous_tin).continuousOn
    (s := Icc lo l28)
  have := ((by unfold NumD1.DR_2_1; fun_prop : Continuous NumD1.DR_2_1).comp continuous_tin).continuousOn
    (s := Icc lo l28)
  unfold Grd1 P1c P2c P1cd P2cd
  fun_prop

omit h hlt hτ in
/-- `cQ1` splits into a continuous part and the `Ξ₃` part. -/
theorem cQ1_split (s : ℝ) :
    cQ1 B τ' τ s = K0 s * cutQ1 (rem1 s) (rem2 s) 0 (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s) (aJ B τ 1 0 s)
        (aJ B τ 1 1 s) (aJ B τ 1 2 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s)
      + Cut.Xi3 s * (epsF s * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s))
      + epsF s * wA s * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s) := by
  have e := K0_R3 s
  have e2 : cQ1 B τ' τ s = K0 s * cutQ1 (rem1 s) (rem2 s) 0 (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s)
        (aJ B τ 1 0 s) (aJ B τ 1 1 s) (aJ B τ 1 2 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s)
        (zJ B τ' τ 2 s)
      + (K0 s * PW0.R3 s) * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s) := by
    simp only [cQ1, cutQ1]; ring
  rw [e2, e]; ring

theorem cQ1_int_on {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) (hpq : p ≤ q) :
    IntervalIntegrable (cQ1 B τ' τ) volume p q := by
  have hz := fun k => cz h hlt hτ k
  have ha := fun i r => ca h hlt hτ i r
  have ce := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
  have cw := continuous_wA.continuousOn (s := Icc lo hi)
  have c0 : ContinuousOn (fun s => K0 s * cutQ1 (rem1 s) (rem2 s) 0 (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s)
      (aJ B τ 1 0 s) (aJ B τ 1 1 s) (aJ B τ 1 2 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s)
      (zJ B τ' τ 2 s)) (Icc lo hi) := by
    have := continuous_K0.continuousOn (s := Icc lo hi)
    have := continuous_rem1.continuousOn (s := Icc lo hi); have := continuous_rem2.continuousOn (s := Icc lo hi)
    have := hz 0; have := hz 1; have := hz 2
    have := ha 0 0; have := ha 0 1; have := ha 0 2; have := ha 1 0; have := ha 1 1; have := ha 1 2
    have := ha 2 0; have := ha 2 1
    unfold cutQ1; fun_prop
  have c3 : ContinuousOn (fun s => epsF s * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)) (Icc lo hi) := by
    have := hz 1; have := hz 2; have := ha 2 0; fun_prop
  have c4 : ContinuousOn (fun s => epsF s * wA s * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s))
      (Icc lo hi) := by
    have := hz 1; have := hz 2; have := ha 2 0; fun_prop
  have i3 := Cut.Xi3_mul_intervalIntegrable c3
  have hall : IntervalIntegrable (cQ1 B τ' τ) volume lo hi := by
    have e : cQ1 B τ' τ = fun s => K0 s * cutQ1 (rem1 s) (rem2 s) 0 (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s)
        (aJ B τ 1 0 s) (aJ B τ 1 1 s) (aJ B τ 1 2 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s)
        (zJ B τ' τ 2 s)
      + Cut.Xi3 s * (epsF s * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s))
      + epsF s * wA s * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s) := funext cQ1_split
    rw [e]
    exact ((c0.intervalIntegrable_of_Icc Cut.lohi).add i3).add (c4.intervalIntegrable_of_Icc Cut.lohi)
  exact hall.mono_set (by rw [uIcc_of_le Cut.lohi, uIcc_of_le hpq]; exact Icc_subset_Icc hp hq)

/-- **The ramp cutoff terms at level 1** (one `τ`). -/
theorem cutRamp_at (hN : NumD1.NumD1) :
    (∫ s in lo..l28, cQ1 B τ' τ s)
      ≤ (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
        + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
        + (∫ s in lo..l28, Asm1.Ftop1 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
        + (∫ s in lo..l28, Asm1.F12 (Real.exp s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|)
        + Asm1.Ky13 * (∫ s in lo..l28, Asm1.Fy13 (Real.exp s) * zJ B τ' τ 1 s ^ 2)
        + Asm1.delta13 * Asm0.aminR * (∫ s in lo..l28, Th s * zJ B τ' τ 3 s ^ 2) := by
  have hpq : lo ≤ l28 := lo_lt_l28.le
  have hq : l28 ≤ hi := l28_lt_hi.le
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl hq
  have cz0 := (cz h hlt hτ 0).mono hsub; have cz1 := (cz h hlt hτ 1).mono hsub
  have cz2 := (cz h hlt hτ 2).mono hsub; have cz3 := (cz h hlt hτ 3).mono hsub
  have cG := Gr1_cont h hlt hτ; have cGd := Grd1_cont h hlt hτ
  have icQ := cQ1_int_on h hlt hτ le_rfl hq hpq
  have iGz : IntervalIntegrable (fun s => Gr1 B τ s * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)) volume lo l28 :=
    (cG.mul (cz1.mul cz2)).intervalIntegrable_of_Icc (μ := volume) hpq
  have iR : IntervalIntegrable (fun s => cQ1 B τ' τ s - Gr1 B τ s * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)) volume lo l28 :=
    icQ.sub iGz
  have eC : (∫ s in lo..l28, cQ1 B τ' τ s) = (∫ s in lo..l28, Gr1 B τ s * (zJ B τ' τ 1 s * zJ B τ' τ 2 s))
      + ∫ s in lo..l28, (cQ1 B τ' τ s - Gr1 B τ s * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)) := by
    rw [← intervalIntegral.integral_add iGz iR]; congr 1; funext s; ring
  have eD := ibp_half hpq cG cGd cz1 cz2 (fun s hs => Gr1_hasDerivAt h hlt hτ hs)
    (fun s hs => dz h hlt hτ 1 (ramp_sub hs)) (Gr1_ends B τ).1 (Gr1_ends B τ).2
  have cId : ContinuousOn (fun s => (-(1 / 2)) * Grd1 B τ s * zJ B τ' τ 1 s ^ 2) (Icc lo l28) :=
    (continuousOn_const.mul cGd).mul (cz1.pow 2)
  have iId := cId.intervalIntegrable_of_Icc (μ := volume) hpq
  -- the right-hand side pieces
  have cK := continuous_K0.continuousOn (s := Icc lo l28)
  have f1 : ContinuousOn (fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      (Icc lo l28) := (cK.mul (cont_profR _).continuousOn).mul (cz0.pow 2)
  have f2 : ContinuousOn (fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
      (Icc lo l28) := (cK.mul (cont_profR _).continuousOn).mul (cz1.pow 2)
  have f3 : ContinuousOn (fun s => Asm1.Ftop1 (Real.exp s) * zJ B τ' τ 2 s ^ 2) (Icc lo l28) := by
    have e : (fun s => Asm1.Ftop1 (Real.exp s)) = fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_topJ_1 (tin s) :=
      funext Ftop1_exp
    exact (show ContinuousOn (fun s => Asm1.Ftop1 (Real.exp s)) (Icc lo l28) by
      rw [e]; exact cK.mul (cont_profR _).continuousOn).mul (cz2.pow 2)
  have f4 : ContinuousOn (fun s => Asm1.F12 (Real.exp s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|) (Icc lo l28) := by
    have e : (fun s => Asm1.F12 (Real.exp s))
        = fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls12_data_1_1 (tin s) := funext F12_exp
    exact (show ContinuousOn (fun s => Asm1.F12 (Real.exp s)) (Icc lo l28) by
      rw [e]; exact cK.mul (cont_profR _).continuousOn).mul (cz1.mul cz2).abs
  have f5 : ContinuousOn (fun s => Asm1.Ky13 * (Asm1.Fy13 (Real.exp s) * zJ B τ' τ 1 s ^ 2)) (Icc lo l28) :=
    continuousOn_const.mul (cont_Fy13.continuousOn.mul (cz1.pow 2))
  have f6 : ContinuousOn (fun s => Asm1.delta13 * Asm0.aminR * (Th s * zJ B τ' τ 3 s ^ 2)) (Icc lo l28) :=
    continuousOn_const.mul (PW0.continuous_Th.continuousOn.mul (cz3.pow 2))
  have i1 := f1.intervalIntegrable_of_Icc (μ := volume) hpq; have i2 := f2.intervalIntegrable_of_Icc (μ := volume) hpq
  have i3 := f3.intervalIntegrable_of_Icc (μ := volume) hpq; have i4 := f4.intervalIntegrable_of_Icc (μ := volume) hpq
  have i5 := f5.intervalIntegrable_of_Icc (μ := volume) hpq; have i6 := f6.intervalIntegrable_of_Icc (μ := volume) hpq
  have key : (∫ s in lo..l28, ((-(1 / 2)) * Grd1 B τ s * zJ B τ' τ 1 s ^ 2
        + (cQ1 B τ' τ s - Gr1 B τ s * (zJ B τ' τ 1 s * zJ B τ' τ 2 s))))
      ≤ ∫ s in lo..l28, (K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2
        + K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2
        + Asm1.Ftop1 (Real.exp s) * zJ B τ' τ 2 s ^ 2
        + Asm1.F12 (Real.exp s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|
        + Asm1.Ky13 * (Asm1.Fy13 (Real.exp s) * zJ B τ' τ 1 s ^ 2)
        + Asm1.delta13 * Asm0.aminR * (Th s * zJ B τ' τ 3 s ^ 2)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (iId.add iR) (((((i1.add i2).add i3).add i4).add i5).add i6)
      fun s hs => ?_
    have hs' := ramp_sub hs
    have hy : Real.exp s ∈ Icc (14 : ℝ) 28 := exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
    have hR := h.toReg
    have hb0 := h.box_ramp τ hτ _ hy
    have hb : BoxAt B (1 / 20) (9 / 10) (1 / 50) (52 / 100) τ (Real.exp s) :=
      box_mono hb0 le_rfl (by norm_num) le_rfl le_rfl
    have hU : |Usl B τ s| ≤ 1 / 20 := U_le h hτ (hy.2.trans (by norm_num)) hN.uprof.U_60 (by norm_num)
    obtain ⟨⟨c00, c01, c02, c10, c11, c20, c21, -, -⟩, c12⟩ :=
      coef_bounds1 hR hlt hτ hs' hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
        (PW0.supsA_R hN.fab) (PW0.supsB_R hN.fab)
    obtain ⟨hz0, hz1⟩ := zbox hR hlt hτ hs' hb
    obtain ⟨b1, b2, b3, -, -, -, -⟩ := ramp_basis hs
    have hK := K0_nonneg s
    have hK' : 0 < K0 s := mul_pos (epsF_pos s) (om_pos s)
    have pt := ramp1_pt (t := tin s) hK c00 c01 c02 c10 c11 c12 c20 c21 hz0 (hz1.trans (by norm_num))
    have ht0 : 0 ≤ tin s := (tin_mem hs).1.le
    have y := ramp1_young_pt (z1 := zJ B τ' τ 1 s) (z3 := zJ B τ' τ 3 s) ht0 hK'
    rw [← Th_ramp h hlt hτ hs] at y
    rw [Ftop1_exp, F12_exp, Fy13_exp]
    have e : (-(1 / 2)) * Grd1 B τ s * zJ B τ' τ 1 s ^ 2 + (cQ1 B τ' τ s - Gr1 B τ s * (zJ B τ' τ 1 s * zJ B τ' τ 2 s))
        = K0 s * (NumD1.DR_1_0 (tin s) * (12 * aJ B τ 0 0 s - 10 * aJ B τ 0 1 s + 2 * aJ B τ 0 2 s)
              * (zJ B τ' τ 0 s * zJ B τ' τ 1 s)
            + NumD1.DR_1_0 (tin s) * (-10 * aJ B τ 0 0 s + 4 * aJ B τ 0 1 s + 12 * aJ B τ 1 0 s - 10 * aJ B τ 1 1 s
              + 2 * aJ B τ 1 2 s) * zJ B τ' τ 1 s ^ 2
            + NumD1.DR_3_0 (tin s) * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)
            + NumD1.DR_1_0 (tin s) * (-3 * aJ B τ 1 0 s - 5 * aJ B τ 2 0 s - aJ B τ 2 1 s) * zJ B τ' τ 2 s ^ 2
            + NumD1.DR_2_0 (tin s) * (4 * aJ B τ 2 0 s) * zJ B τ' τ 2 s ^ 2)
          + (-(1 / 2)) * (K0 s * (NumD1.DR_1_1 (tin s) * (2 * aJ B τ 0 0 s - 2 * aJ B τ 1 0 s + 2 * aJ B τ 1 1 s
              + 4 * aJ B τ 2 0 s)
            - 4 * NumD1.DR_1_0 (tin s) * (2 * aJ B τ 0 0 s - 2 * aJ B τ 1 0 s + 2 * aJ B τ 1 1 s + 4 * aJ B τ 2 0 s)
            + NumD1.DR_1_0 (tin s) * (2 * aJ B τ 0 1 s - 2 * aJ B τ 1 1 s + 2 * aJ B τ 1 2 s + 4 * aJ B τ 2 1 s)
            + NumD1.DR_2_1 (tin s) * (-2 * aJ B τ 1 0 s - 6 * aJ B τ 2 0 s)
            - 4 * NumD1.DR_2_0 (tin s) * (-2 * aJ B τ 1 0 s - 6 * aJ B τ 2 0 s)
            + NumD1.DR_2_0 (tin s) * (-2 * aJ B τ 1 1 s - 6 * aJ B τ 2 1 s))) * zJ B τ' τ 1 s ^ 2 := by
      simp only [cQ1, cutQ1, Gr1, Grd1, P1c, P2c, P1cd, P2cd, b1, b2, b3]; ring
    rw [e]
    have hR' : K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_topJ_1 (tin s) * zJ B τ' τ 2 s ^ 2
        = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_topJ_1 (tin s) * zJ B τ' τ 2 s ^ 2 := rfl
    have ey : Asm1.Ky13 * ((NumD1.prof NumD1.D3R NumD1.c_F2_ramp_1_cls13_young_1 (tin s)
        / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s * zJ B τ' τ 1 s ^ 2)
        = Asm1.Ky13 * ((NumD1.prof NumD1.D3R NumD1.c_F2_ramp_1_cls13_young_1 (tin s)
          / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s) * zJ B τ' τ 1 s ^ 2 := by ring
    rw [ey]
    have e6 : Asm1.delta13 * Asm0.aminR * (Th s * zJ B τ' τ 3 s ^ 2)
        = Asm1.delta13 * Asm0.aminR * Th s * zJ B τ' τ 3 s ^ 2 := by ring
    rw [e6]
    linarith
  rw [eC, eD, ← intervalIntegral.integral_add iId iR]
  refine key.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end Fixed

/-- **`CutRampSpec`** (unit D, ramp). -/
theorem cutRampSpec_holds : CutRampSpec := fun _ _ _ _ _ h hN hlt _ hτ => cutRamp_at h hlt hτ hN

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.cutRampSpec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cutRampSpec_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.cQ1_int_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cQ1_int_on
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.Gr1_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gr1_hasDerivAt

end CWFlow.Hairclip.Step3.SA.D1.PW1
