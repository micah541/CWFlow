import CWFlow.Hairclip.SAD1.PW2OutJets
import CWFlow.Hairclip.SAD1.PW2OutPt
import CWFlow.Hairclip.SAD1.PW2OutTools
import CWFlow.Hairclip.SAD1.PW1Out

/-!
# D1_L2 fork D3: **`CutOutSpec2`** — the outer-annulus cutoff terms at level 2

Records `writeup/lean_wp/D1_L2/LOG_D3.md`. New file. Route: chain `outer_L2.py` level 2 with the Leibniz factor of
`ε = e^{−4s}` restored and the parameters of the addendum `s1spec/step3nl_v4c_outer2_addendum` (μ₀₂ = 131/20, μ₁₂ = 463/100,
δ₍₂,₄₎ = 423/10000, chain μ = 131/1000, δ_T5 = 93/10⁷, T5 as one sup: field `T5comb`); fields of `NumD1L2` (export L2c):

1. `cQ2_out_le` (`PW2OutFTC`): one FTC for the integrations by parts (T4 pairs (0,3), (1,3); Lemma P(i) pairs (2,3), (3,3);
   T7 for (2,2,3)); the point term at `ln 350` is `−εω(350)A₂(350)(120/ln³2)z₂(350)² ≤ 0`;
2. `fo_pt` (`PW2OutPt`) + `jets_O`: the post-IBP integrand into the classes;
3. `fo_le_D`: T2 with AM–GM (μ₀₂, μ₁₂), T3 (Young against `δ₂₄a_oΘz₄²`), envelopes `|w| ≤ K e`;
4. T6 (`t6_int`), the (2,3)-chain AM–GM with `θ*`, T5 (`t5_int`) and the field `T5comb`.

Output constants `k0, k1, k2, dl` (exact formulas in the field literals; values in `D1_L2/out/d3_consts.json`).
-/

open Set Real MeasureTheory intervalIntegral

set_option linter.dupNamespace false

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D3

open Cut (tout)
open PW0 (Th K0 aO K0_nonneg)
open LemmaO (coefA coefB coefA1 coefA2 coefB1 sPoly)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-! ### Constants (field literals of `NumD1L2.NumOuter2`, export L2c; parameters of the addendum) -/

/-- `NumOuter2.cls02_sup_w`. -/ def s02 : ℝ := 1.901320125787e-9
/-- `NumOuter2.cls12_sup_w`. -/ def s12 : ℝ := 1.689498346065e-8
/-- `NumOuter2.cls22_sup_w`. -/ def s22 : ℝ := 1.4553567035549e-7
/-- `NumOuter2.cls24_sup_w2_over_Theta`. -/ def s24 : ℝ := 7.6534129247832e-8
/-- `NumOuter2.cls222_K`. -/ def K222 : ℝ := 1.1366649077025e5
/-- `NumOuter2.cls223a1_Kprime`. -/ def Ka : ℝ := 1.9482089850067e4
/-- `NumOuter2.cls223b0_Kprime`. -/ def Kb : ℝ := 2.6787873559825e4
/-- `NumOuter2.cls23_K`. -/ def K23 : ℝ := 2.2730345983907e4
/-- `NumOuter2.sup_e1`. -/ def e1 : ℝ := 7.6911692129824e-12
/-- `NumOuter2.sup_e2_over_theta`. -/ def e2 : ℝ := 5.3311122344754e-12
/-- `NumOuter2.T5comb`. -/ def T5c : ℝ := 1.5598212566782e-10
def mu02 : ℝ := 131 / 20
def mu12 : ℝ := 463 / 100
def d24 : ℝ := 423 / 10000
def muC : ℝ := 131 / 1000
def dT5 : ℝ := 93 / 10 ^ 7
def Zo1 : ℝ := 583 / 500
/-- Envelope coefficient of `e|z₂|³` (T6 + the two T7 classes). -/
def Ke : ℝ := K222 + Ka / 3 + Kb / 3
/-- Coefficient of `∫e|z₂||z₃|` after T6 (the (2,3)-chain). -/
def CA : ℝ := K23 + 2 * Zo1 * Ke
/-- The `z₂²` coefficient before T6/T5. -/
def c2a : ℝ := s02 / (2 * mu02) + s12 / (2 * mu12) + s22 + s24 / (4 * d24 * aO)

/-- **Outputs.** -/
def k0 : ℝ := s02 * mu02 / 2
def k1 : ℝ := s12 * mu12 / 2
def k2 : ℝ := c2a + Zo1 * e1 * Ke + CA * (muC / 2 * T5c + e2 / (2 * muC))
def dl : ℝ := d24 + CA * muC * dT5 / 2

theorem aO_eq : aO = 16 / 25 := by unfold aO; norm_num

theorem young_div {x y c : ℝ} (hc : 0 < c) : x * y ≤ c * y ^ 2 + x ^ 2 / (4 * c) := by
  have h : c * y ^ 2 + x ^ 2 / (4 * c) - x * y = (2 * c * y - x) ^ 2 / (4 * c) := by field_simp; ring
  have : 0 ≤ (2 * c * y - x) ^ 2 / (4 * c) := by positivity
  linarith

/-! ### Pointwise -/

/-- The final pointwise density. -/
def Dd (B : BSData) (τ' τ s : ℝ) : ℝ :=
  k0 * zJ B τ' τ 0 s ^ 2 + k1 * zJ B τ' τ 1 s ^ 2 + c2a * zJ B τ' τ 2 s ^ 2
    + d24 * aO * (Th s * zJ B τ' τ 4 s ^ 2) + Ke * (eo s * |zJ B τ' τ 2 s| ^ 3)
    + K23 * (eo s * (|zJ B τ' τ 2 s| * |zJ B τ' τ 3 s|))

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (hN : NumD1.NumD1)
  (hN2 : NumD1L2.NumD1L2)
include h hlt hτ hN hN2

theorem fo_le_D {s : ℝ} (hs : s ∈ Ioo l350 hi) : Fo B τ' τ s ≤ Dd B τ' τ s := by
  obtain ⟨j00, j01, j02, j03, j10, j11, j12, j13, j20, j21, j22, j23, jB, jA, jB1, jA2, jv, hz0, hz1, hmin⟩ :=
    jets_O h hlt hτ hN hN2 hs
  have hk := K0_nonneg s
  have hF := fo_pt (k := K0 s) (p10 := ro 1 0 s) (p11 := ro 1 1 s) (p12 := ro 1 2 s) (p20 := ro 2 0 s)
    (p21 := ro 2 1 s) (p22 := ro 2 2 s) (p30 := ro 3 0 s) (p31 := ro 3 1 s)
    (a00 := aJ B τ 0 0 s) (a01 := aJ B τ 0 1 s) (a02 := aJ B τ 0 2 s) (a03 := aJ B τ 0 3 s) (a10 := aJ B τ 1 0 s)
    (a11 := aJ B τ 1 1 s) (a13 := aJ B τ 1 3 s) (a20 := aJ B τ 2 0 s) (a21 := aJ B τ 2 1 s) (a22 := aJ B τ 2 2 s)
    (r12 := aJ B τ 1 2 s - coefB (zJ B τ' τ 0 s + PW0.Uk B τ 0 s) * zJ B τ' τ 3 s)
    (r23 := aJ B τ 2 3 s - coefA1 (zJ B τ' τ 0 s + PW0.Uk B τ 0 s) * zJ B τ' τ 3 s)
    (cB := coefB (zJ B τ' τ 0 s + PW0.Uk B τ 0 s)) (cA := coefA1 (zJ B τ' τ 0 s + PW0.Uk B τ 0 s))
    (cB1 := coefB1 (zJ B τ' τ 0 s + PW0.Uk B τ 0 s)) (cA2 := coefA2 (zJ B τ' τ 0 s + PW0.Uk B τ 0 s))
    (v1 := zJ B τ' τ 1 s + PW0.Uk B τ 1 s) (z0 := zJ B τ' τ 0 s) (z1 := zJ B τ' τ 1 s) (z2 := zJ B τ' τ 2 s)
    (z3 := zJ B τ' τ 3 s) (z4 := zJ B τ' τ 4 s)
    j00 j01 j02 j03 j10 j11 j12 j13 j20 j21 j22 j23 jB jA jB1 jA2 jv hz0 hz1 hk
  refine le_trans (le_of_eq ?_) (le_trans hF ?_)
  · unfold Fo; ring
  clear hF
  -- the classes
  set t := tout s with ht_def
  have ht := PW0.tout_mem hs
  have hI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hKy : K0 s = NumD1.epsOmY (NumD1.yO t) := by rw [ht_def, PW0.yO_tout, PW0.K0_eq]
  have hK0 : 0 < K0 s := mul_pos (PW0.epsF_pos s) (PW0.om_pos s)
  set z0 := zJ B τ' τ 0 s; set z1 := zJ B τ' τ 1 s; set z2 := zJ B τ' τ 2 s; set z3 := zJ B τ' τ 3 s
  set z4 := zJ B τ' τ 4 s
  have a0 := abs_nonneg z0; have a1 := abs_nonneg z1; have a2 := abs_nonneg z2; have a3 := abs_nonneg z3
  have a4 := abs_nonneg z4
  have hro : ∀ m q, |ro m q s| = |NumD1L2.BO m q t| := fun m q => rfl
  -- the class sums equal the `prof` of the field lists
  have pf : ∀ (l : NumD1.Comps) (X : ℝ), NumD1.prof NumD1L2.BO l t = X → ∀ {lit : ℝ},
      NumD1.prof NumD1L2.BO l t * NumD1.epsOmY (NumD1.yO t) ≤ lit → K0 s * X ≤ lit := by
    intro l X hX lit hw; rw [hKy, ← hX, mul_comm]; exact hw
  have P02 := pf _ (1.250304941755e2 * |ro 1 0 s| + 1.1425636300402e1 * |ro 1 1 s| + 1.1425636300402e1 * |ro 2 0 s|)
    (by simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls02_sup_w, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hro]; ring) (hN2.outer.cls02_sup_w t hI)
  have P12 := pf _ (8.9047130483753e2 * |ro 1 0 s| + 1.088745703877e2 * |ro 1 1 s| + 1.088745703877e2 * |ro 2 0 s|)
    (by simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls12_sup_w, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hro]; ring) (hN2.outer.cls12_sup_w t hI)
  have P22 := pf _ (1.1646397951993e3 * |ro 1 0 s| + 1.7453529086328e2 * |ro 1 1 s| + 8.4411835464623e0 * |ro 1 2 s|
      + 1.86013468453e2 * |ro 2 0 s| + 2.4104138461839e1 * |ro 2 1 s| + 2.0000055804889e0 * |ro 2 2 s|
      + 5.0390952993265e0 * |ro 3 0 s| + 1.0000027902445e0 * |ro 3 1 s|)
    (by simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls22_sup_w, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hro]; ring) (hN2.outer.cls22_sup_w t hI)
  -- envelope classes
  have hev : eo s = K0 s * (t * (1 - t) ^ 4) := rfl
  have env : ∀ (l : NumD1.Comps) (X : ℝ) {Kl : ℝ}, NumD1.prof NumD1L2.BO l t = X → NumD1L2.OuterEnv l Kl →
      (∀ c ∈ l, (c.1 = 1 ∧ c.2.1 = 0) ∨ (c.1 = 1 ∧ c.2.1 = 1) ∨ (c.1 = 2 ∧ c.2.1 = 0)) →
      K0 s * X ≤ Kl * eo s := by
    intro l X Kl hX hf hl
    have := mul_le_mul_of_nonneg_left (NumD1L2.outerEnv_link hf hl hI) hK0.le
    rw [← hX, hev]; exact this.trans (le_of_eq (by ring))
  have E222 := env _ (1.7183294102188e2 * |ro 1 0 s| + 9.0919862128799e0 * |ro 1 1 s| + 9.0919862128799e0 * |ro 2 0 s|)
    (by simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls222_K, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hro]; ring) hN2.outer.cls222_K (by
    intro c hc; simp [NumD1L2.c_F4_outer_2_cls222_K] at hc; rcases hc with rfl | rfl | rfl <;> simp)
  have E23 := env _ (4.8277457222319e1 * |ro 1 0 s| + 1.8173581590581e0 * |ro 1 1 s| + 1.8173581590581e0 * |ro 2 0 s|)
    (by simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls23_K, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hro]; ring) hN2.outer.cls23_K (by
    intro c hc; simp [NumD1L2.c_F4_outer_2_cls23_K] at hc; rcases hc with rfl | rfl | rfl <;> simp)
  have Ea := env _ (2.446915972978e1 * |ro 1 0 s| + 3.1172524150462e0 * |ro 1 1 s|)
    (by simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls223a1_Kprime, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hro]; ring) hN2.outer.cls223a1_Kprime (by
    intro c hc; simp [NumD1L2.c_F4_outer_2_cls223a1_Kprime] at hc; rcases hc with rfl | rfl <;> simp)
  have Eb := env _ (3.3645094616641e1 * |ro 1 0 s| + 4.2862220732496e0 * |ro 1 1 s|)
    (by simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls223b0_Kprime, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hro]; ring) hN2.outer.cls223b0_Kprime (by
    intro c hc; simp [NumD1L2.c_F4_outer_2_cls223b0_Kprime] at hc; rcases hc with rfl | rfl <;> simp)
  -- T3 class (2,4)
  have hq3 : 0 < 1 + 3 * t + 6 * t ^ 2 := by nlinarith [hI.1]
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hS : 1 - sPoly t = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := NumD1.one_sub_sPoly_eq t
  have hTh : Th s = K0 s * ((1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2)) ^ 2 := by rw [PW1.Th_out hs, ← hS]
  have hThp : 0 < Th s := by rw [hTh]; positivity
  set P3 := 1.8699725251983e1 * |NumD1L2.BO3 1 0 t| + 4.0000111609777e0 * |NumD1L2.BO3 2 0 t| with hP3
  have hP24 : 1.8699725251983e1 * |ro 1 0 s| + 4.0000111609777e0 * |ro 2 0 s| = (1 - t) ^ 3 * P3 := by
    obtain ⟨b1, b2⟩ := NumD1L2.BO_eq_t3 t
    rw [hro, hro, b1, b2, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1t.le 3)]; ring
  have w24 := hN2.outer.cls24_sup_w2_over_Theta t hI
  have w24' : (P3 / (1 + 3 * t + 6 * t ^ 2)) ^ 2 * K0 s ≤ s24 := by
    rw [hKy]; unfold s24; refine le_trans (le_of_eq ?_) w24
    simp only [NumD1.prof, NumD1L2.c_F4_outer_2_cls24_sup_w2_over_Theta, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hP3]; ring
  have hd : 0 < d24 * aO * Th s := by unfold d24; rw [aO_eq]; positivity
  have hc4 : 0 < 4 * d24 * aO := by unfold d24; rw [aO_eq]; norm_num
  have f24 : K0 s * (1.8699725251983e1 * |ro 1 0 s| + 4.0000111609777e0 * |ro 2 0 s|) * (|z2| * |z4|)
      ≤ d24 * aO * (Th s * z4 ^ 2) + s24 / (4 * d24 * aO) * z2 ^ 2 := by
    have y := young_div (x := K0 s * (1.8699725251983e1 * |ro 1 0 s| + 4.0000111609777e0 * |ro 2 0 s|) * |z2|)
      (y := |z4|) hd
    have e : (K0 s * (1.8699725251983e1 * |ro 1 0 s| + 4.0000111609777e0 * |ro 2 0 s|) * |z2|) ^ 2
        / (4 * (d24 * aO * Th s)) = ((P3 / (1 + 3 * t + 6 * t ^ 2)) ^ 2 * K0 s) * z2 ^ 2 / (4 * d24 * aO) := by
      rw [hP24, hTh, ← sq_abs z2]
      unfold d24; rw [aO_eq]
      field_simp [hK0.ne', h1t.ne', hq3.ne']
    rw [e, sq_abs z4] at y
    have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w24' (sq_nonneg z2)) hc4.le
    have e2 : s24 * z2 ^ 2 / (4 * d24 * aO) = s24 / (4 * d24 * aO) * z2 ^ 2 := by ring
    linear_combination y + m + e2
  -- AM–GM for (0,2), (1,2)
  have G02 : |z0| * |z2| ≤ mu02 / 2 * z0 ^ 2 + 1 / (2 * mu02) * z2 ^ 2 := by
    have y := young_div (x := |z2|) (y := |z0|) (c := mu02 / 2) (by unfold mu02; norm_num)
    rw [sq_abs, sq_abs] at y
    have hm : (0 : ℝ) < mu02 := by unfold mu02; norm_num
    have e : z2 ^ 2 / (4 * (mu02 / 2)) = 1 / (2 * mu02) * z2 ^ 2 := by field_simp; ring
    linear_combination y + e
  have G12 : |z1| * |z2| ≤ mu12 / 2 * z1 ^ 2 + 1 / (2 * mu12) * z2 ^ 2 := by
    have y := young_div (x := |z2|) (y := |z1|) (c := mu12 / 2) (by unfold mu12; norm_num)
    rw [sq_abs, sq_abs] at y
    have hm : (0 : ℝ) < mu12 := by unfold mu12; norm_num
    have e : z2 ^ 2 / (4 * (mu12 / 2)) = 1 / (2 * mu12) * z2 ^ 2 := by field_simp; ring
    linear_combination y + e
  have hs02 : (0 : ℝ) ≤ s02 := by unfold s02; norm_num
  have hs12 : (0 : ℝ) ≤ s12 := by unfold s12; norm_num
  have hM3 : 0 ≤ |z2| * |z2| * |z2| := by positivity
  have f02 := (mul_le_mul_of_nonneg_right P02 (mul_nonneg a0 a2)).trans (mul_le_mul_of_nonneg_left G02 hs02)
  have f12 := (mul_le_mul_of_nonneg_right P12 (mul_nonneg a1 a2)).trans (mul_le_mul_of_nonneg_left G12 hs12)
  have f22 := mul_le_mul_of_nonneg_right P22 (mul_nonneg a2 a2)
  have f222 := mul_le_mul_of_nonneg_right E222 hM3
  have f23 := mul_le_mul_of_nonneg_right E23 (mul_nonneg a2 a3)
  have fa := mul_le_mul_of_nonneg_right Ea hM3
  have fb := mul_le_mul_of_nonneg_right Eb hM3
  have e22 : |z2| * |z2| = z2 ^ 2 := by rw [← sq, sq_abs]
  have e3 : |z2| ^ 3 = |z2| * |z2| * |z2| := by ring
  unfold Dd k0 k1 c2a Ke
  rw [e3]
  unfold s02 s12 s22 K222 Ka Kb K23
  linear_combination f02 + f12 + f22 + f24 + f222 + f23 + (1 / 3 : ℝ) * fa + (1 / 3 : ℝ) * fb + (1.4553567035549e-7 : ℝ) * e22

end Fixed

end CWFlow.Hairclip.Step3.SA.D1.PW2.D3
