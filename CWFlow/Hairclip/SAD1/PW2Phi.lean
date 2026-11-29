import CWFlow.Hairclip.SAD1.PW2PhiTrue
import CWFlow.Hairclip.SAD1.Asm2Stmt
import CWFlow.Hairclip.SAD1.Asm0Lit

/-!
# D1_L2 fork D2: Lemma Φ for the cubic ramp density (`PW2.PhiSpec`), the chain's cube route

Records `writeup/lean_wp/D1_L2/LOG_D2.md`. New file. Pointwise in time (`cube_true`, then majorants):
`rampC3(σ) ≤ c_A K₂(σ) + c_B GG(σ) + C₀`, with `K₂ = (1+ρ_M)convK(FR; V)₂`, `GG = 2(1+ρ_M)convK(FR; V)₃ + (25/2)K₂`
(`V` = the majorant jets `Vf`, `V₃ ≤ J₃`), `F_max ≥ K₂` from `√Λ ≤ peak`, the Hölder step `K₂^{3/4}GG^{1/4} ≤ ¾λK₂ + ¼λ⁻³GG`
(`SA.mix_le`) at a rational `λ`, and `C₀ = (1+η⁻¹)²(dR₂ + χR₂)convDg(FR)₂`. Time integration: the triples of `K₂`, `K₃`
(`Asm2.S.tr_comb4`) and of the constant `C₀`. Constants: `λ`, `η` = the pre-check points (`tools/d2_tree.py`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D2

open Time (TrBound)
open Conv TR
open Asm0 (trB_mono trB_smul trB_d_nonneg Je Je_nonneg Glit_nonneg rhoT_one_nonneg rho0 rhoM convDg_nonneg)
open Asm2.S (Vf Jx X3 X2 X1 X0 tr_comb4 convK2_comb convK3_comb X3_mono VSq3_le J3f)

/-! ### Constants -/

/-- The Hölder point `λ ≈ (GG/K₂)^{1/4}` (pre-check). -/
def lamP : ℝ := 18564965895321 / 638756044555
/-- The cube split point `η` (pre-check, `trc`). -/
def etaP : ℝ := 62801819 / 961016144455

theorem lamP_pos : 0 < lamP := by unfold lamP; norm_num
theorem etaP_pos : 0 < etaP := by unfold etaP; norm_num

/-- The box jets from `√Λ ≤ peak`: `V₀² ≤ peak²/μ`, `V₂² ≤ peak²/(με_I)`, `V₁² ≤ √(V₀²V₂²) + c₁V₀²`. -/
def V0b : ℝ := peak ^ 2 / muL
def V2b : ℝ := peak ^ 2 / (muL * epsI)
def Vbox (m : ℕ) : ℝ := if m = 0 then V0b else if m = 1 then √V0b * √V2b + c1W * V0b else V2b

/-- `F_max = (1+ρ_M)convK(FR; V_box)₂`. -/
def Fm : ℝ := (1 + rhoM) * convK FR Vbox NumD1.Glit 2

/-- The `w`-coefficient `(1+η)²(1+β₂₂)³√(1+κ)√F_max/√m_lo`. -/
def cW : ℝ := (1 + etaP) ^ 2 * (1 + b22R) ^ 3 * (√(1 + kapP) / √mLo) * √Fm
def cA : ℝ := cW * (1 / √ellLo + √2 * (3 / 4 * lamP))
def cB : ℝ := cW * (√2 * (1 / 4 * (lamP ^ 3)⁻¹))
/-- The `d`-part constant (per unit time). -/
def C0 : ℝ := (1 + etaP⁻¹) ^ 2 * (dRamp 2 + chiRamp 2) * convDg rhoM dW XRamp FR 2

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `K₂(σ)`, `K₃(σ)`, `GG(σ)` along the majorant jets. -/
def K2f (B : BSData) (D : SlowData) (σ : ℝ) : ℝ := (1 + rhoM) * convK FR (Vf B D σ) NumD1.Glit 2
def K3f (B : BSData) (D : SlowData) (σ : ℝ) : ℝ := (1 + rhoM) * convK FR (Vf B D σ) NumD1.Glit 3
def GGf (B : BSData) (D : SlowData) (σ : ℝ) : ℝ := 2 * K3f B D σ + 25 / 2 * K2f B D σ

theorem rhoM_one_nonneg : 0 ≤ 1 + rhoM := by unfold rhoM kapMix rhoR; norm_num

theorem convK_nonneg (a J G : ℕ → ℝ) (k : ℕ) : 0 ≤ convK a J G k := by unfold convK; positivity

/-! ### The box from `√Λ ≤ peak` -/

theorem VSq_box (h : SAHypT S D B τ' N2) {σ : ℝ} (hσ : σ ∈ Icc B.τ₁ τ') :
    VSq (B.w D σ) 0 ≤ V0b ∧ VSq (B.w D σ) 2 ≤ V2b := by
  have hL := h.lam_peak σ hσ
  have hE := energyE_nonneg S h.sigmaTip (B.w D σ)
  have h0 := VSq_nonneg (B.w D σ) 0; have h2 := VSq_nonneg (B.w D σ) 2
  change Lam S (B.w D σ) ≤ peak ^ 2 at hL
  unfold Lam energyEI at hL
  have hmu : (0 : ℝ) < muL := by unfold muL; norm_num
  have heI : (0 : ℝ) < epsI := by unfold epsI; norm_num
  have e : muL * (VSq (B.w D σ) 0 + epsI * VSq (B.w D σ) 2)
      = muL * VSq (B.w D σ) 0 + muL * epsI * VSq (B.w D σ) 2 := by ring
  have p0 := mul_nonneg hmu.le h0
  have p2 := mul_nonneg (mul_nonneg hmu.le heI.le) h2
  constructor
  · unfold V0b; rw [le_div_iff₀ hmu]; linarith
  · unfold V2b; rw [le_div_iff₀ (mul_pos hmu heI)]; linarith

theorem K2f_le_Fm (h : SAHypT S D B τ' N2) {σ : ℝ} (hσ : σ ∈ Icc B.τ₁ τ') : K2f B D σ ≤ Fm := by
  obtain ⟨b0, b2⟩ := VSq_box h hσ
  have hi := h.interp σ hσ 1 (by simp)
  have b1 : VSq (B.w D σ) 1 ≤ √V0b * √V2b + c1W * V0b := by
    refine hi.trans ?_
    simp only [show (1 : ℕ) - 1 = 0 from rfl, show (1 : ℕ) + 1 = 2 from rfl]
    have := Real.sqrt_le_sqrt (mul_le_mul b0 b2 (VSq_nonneg _ _) ((VSq_nonneg _ _).trans b0))
    rw [Real.sqrt_mul ((VSq_nonneg _ _).trans b0)] at this
    have := mul_le_mul_of_nonneg_left b0 Asm2.S.c1W_nonneg
    linarith
  unfold K2f Fm
  refine mul_le_mul_of_nonneg_left ?_ rhoM_one_nonneg
  rw [Asm2.S.convK_two_eq, Asm2.S.convK_two_eq]
  have hG := Glit_nonneg
  have := hG 0; have := hG 1; have := hG 2
  have f0 := FR_nonneg 0; have f1 := FR_nonneg 1; have f2 := FR_nonneg 2
  simp only [Vf, Vbox, show (0 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 3 by decide,
    if_false, if_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
  have hv0 := VSq_nonneg (B.w D σ) 0; have hv1 := VSq_nonneg (B.w D σ) 1; have hv2 := VSq_nonneg (B.w D σ) 2
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have s2 : √(2 * (FR 1 * VSq (B.w D σ) 1 + FR 2 * VSq (B.w D σ) 2))
      ≤ √(2 * (FR 1 * (√V0b * √V2b + c1W * V0b) + FR 2 * V2b)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left b1 f1, mul_le_mul_of_nonneg_left b2 f2])
  have s1 : √(FR 1 * VSq (B.w D σ) 1) ≤ √(FR 1 * (√V0b * √V2b + c1W * V0b)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left b1 f1)
  have s0 : √(FR 0 * VSq (B.w D σ) 0) ≤ √(FR 0 * V0b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left b0 f0)
  have := mul_le_mul_of_nonneg_left s2 (by linarith : (0 : ℝ) ≤ 1 + NumD1.Glit 0)
  have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 2 * NumD1.Glit 1)
  have := mul_le_mul_of_nonneg_left s0 (hG 2)
  linarith

/-! ### The linearisation -/

/-- `√((1+κ)a/ℓ + 2(1+κ)√(ag))/√m · a ≤ √(1+κ)/√m √F (a/√ℓ + √2(¾λa + ¼λ⁻³g))` for `0 ≤ a ≤ F`, `g ≥ 0`. -/
theorem lin_le {a g F κ ℓ m l : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (haF : a ≤ F) (hκ : 0 ≤ 1 + κ) (hℓ : 0 < ℓ) (hm : 0 < m)
    (hl : 0 < l) :
    √((1 + κ) * a / ℓ + 2 * ((1 + κ) * √(a * g))) / √m * a
      ≤ √(1 + κ) / √m * √F * ((1 / √ℓ + √2 * (3 / 4 * l)) * a + √2 * (1 / 4 * (l ^ 3)⁻¹) * g) := by
  have hF : 0 ≤ F := ha.trans haF
  have h1 : √((1 + κ) * a / ℓ + 2 * ((1 + κ) * √(a * g)))
      ≤ √((1 + κ) * a / ℓ) + √(2 * ((1 + κ) * √(a * g))) := by
    rw [Real.sqrt_le_left (by positivity)]
    have p := Real.sq_sqrt (show 0 ≤ (1 + κ) * a / ℓ by positivity)
    have q := Real.sq_sqrt (show 0 ≤ 2 * ((1 + κ) * √(a * g)) by positivity)
    nlinarith [Real.sqrt_nonneg ((1 + κ) * a / ℓ), Real.sqrt_nonneg (2 * ((1 + κ) * √(a * g))),
      mul_nonneg (Real.sqrt_nonneg ((1 + κ) * a / ℓ)) (Real.sqrt_nonneg (2 * ((1 + κ) * √(a * g))))]
  have e1 : √((1 + κ) * a / ℓ) = √(1 + κ) * √a / √ℓ := by
    rw [Real.sqrt_div' _ hℓ.le, Real.sqrt_mul hκ]
  have e2 : √(2 * ((1 + κ) * √(a * g))) = √2 * √(1 + κ) * √(√a * √g) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hκ, Real.sqrt_mul ha]; ring
  have hmix : √a * √(√a * √g) ≤ 3 / 4 * l * a + 1 / 4 * (l ^ 3)⁻¹ * g := SA.mix_le ha hg hl
  have hsa : √a * a ≤ √F * a := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt haF) ha
  have hsb : √(√a * √g) * a = √a * (√a * √(√a * √g)) := by
    rw [← mul_assoc, Real.mul_self_sqrt ha]; ring
  have hsc : √a * (√a * √(√a * √g)) ≤ √F * (3 / 4 * l * a + 1 / 4 * (l ^ 3)⁻¹ * g) :=
    mul_le_mul (Real.sqrt_le_sqrt haF) hmix (by positivity) (Real.sqrt_nonneg _)
  have hm' : 0 < √m := Real.sqrt_pos.mpr hm
  have hℓ' : 0 < √ℓ := Real.sqrt_pos.mpr hℓ
  calc √((1 + κ) * a / ℓ + 2 * ((1 + κ) * √(a * g))) / √m * a
      ≤ (√(1 + κ) * √a / √ℓ + √2 * √(1 + κ) * √(√a * √g)) / √m * a := by
        rw [← e1, ← e2]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hm'.le) ha
    _ = √(1 + κ) / √m * ((√a * a) / √ℓ + √2 * (√(√a * √g) * a)) := by field_simp
    _ ≤ √(1 + κ) / √m * ((√F * a) / √ℓ + √2 * (√F * (3 / 4 * l * a + 1 / 4 * (l ^ 3)⁻¹ * g))) := by
        rw [hsb]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hsa hℓ'.le)
          (mul_le_mul_of_nonneg_left hsc (by positivity))) (by positivity)
    _ = √(1 + κ) / √m * √F * ((1 / √ℓ + √2 * (3 / 4 * l)) * a + √2 * (1 / 4 * (l ^ 3)⁻¹) * g) := by ring

/-! ### The pointwise bound -/

theorem kapP_one_nonneg : 0 ≤ 1 + kapP := by have := kapP_nonneg; linarith

theorem rampC3_pt (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {σ : ℝ} (hσ : σ ∈ Icc B.τ₁ τ') :
    rampC3 B σ ≤ cA * K2f B D σ + cB * GGf B D σ + C0 := by
  have hc := cube_true h hN hσ etaP_pos
  set ρc := rhoT (-S.sigmaTip)
  have hρc := rhoT_one_nonneg (-S.sigmaTip)
  have hρM : 1 + ρc ≤ 1 + rhoM := by have := rhoT_le (-S.sigmaTip); simp only [rhoM]; linarith
  have hG := Glit_nonneg
  have hcK2 : convK FR (fun m => VSq (B.w D σ) m) NumD1.Glit 2 = convK FR (Vf B D σ) NumD1.Glit 2 := by
    rw [Asm2.S.convK_two_eq, Asm2.S.convK_two_eq]; simp [Vf]
  have hcK3 : convK FR (fun m => VSq (B.w D σ) m) NumD1.Glit 3 ≤ convK FR (Vf B D σ) NumD1.Glit 3 := by
    rw [convK3_comb, convK3_comb]
    have e1 : (fun m => VSq (B.w D σ) m) 1 = Vf B D σ 1 := by simp [Vf]
    have e2 : (fun m => VSq (B.w D σ) m) 2 = Vf B D σ 2 := by simp [Vf]
    have e3 : (fun m => VSq (B.w D σ) m) 3 ≤ Vf B D σ 3 := by simp only [Vf]; simpa using VSq3_le h hσ
    have hx3 := X3_mono (FR_nonneg 3) e1 e2 e3
    have hx2 : X2 FR (fun m => VSq (B.w D σ) m) = X2 FR (Vf B D σ) := by simp [X2, Vf]
    have hx1 : X1 FR (fun m => VSq (B.w D σ) m) = X1 FR (Vf B D σ) := by simp [X1, Vf]
    have hx0 : X0 FR (fun m => VSq (B.w D σ) m) = X0 FR (Vf B D σ) := by simp [X0, Vf]
    rw [hx2, hx1, hx0]
    have := hG 0; have := hG 1; have := hG 2; have := hG 3
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := mul_le_mul_of_nonneg_left hx3 (by linarith : (0 : ℝ) ≤ 1 + NumD1.Glit 0)
    linarith
  set a0 := (1 + ρc) * convK FR (fun m => VSq (B.w D σ) m) NumD1.Glit 2
  set g0 := 2 * ((1 + ρc) * convK FR (fun m => VSq (B.w D σ) m) NumD1.Glit 3) + 25 / 2 * a0
  have ha0 : 0 ≤ a0 := mul_nonneg hρc (convK_nonneg _ _ _ _)
  have ha : a0 ≤ K2f B D σ := by
    unfold K2f; rw [← hcK2]; exact mul_le_mul_of_nonneg_right hρM (convK_nonneg _ _ _ _)
  have hg : g0 ≤ GGf B D σ := by
    unfold GGf K3f
    have : (1 + ρc) * convK FR (fun m => VSq (B.w D σ) m) NumD1.Glit 3 ≤ (1 + rhoM) * convK FR (Vf B D σ) NumD1.Glit 3 :=
      mul_le_mul hρM hcK3 (convK_nonneg _ _ _ _) rhoM_one_nonneg
    show 2 * ((1 + ρc) * convK FR (fun m => VSq (B.w D σ) m) NumD1.Glit 3) + 25 / 2 * a0 ≤ _
    linarith
  have hK2n : 0 ≤ K2f B D σ := ha0.trans ha
  have hGGn : 0 ≤ GGf B D σ := by
    unfold GGf K3f; have := convK_nonneg FR (Vf B D σ) NumD1.Glit 3; have := rhoM_one_nonneg; positivity
  have hκ := kapP_one_nonneg
  -- monotonicity of the sup factor
  have hS : √((1 + kapP) * a0 / ellLo + 2 * ((1 + kapP) * √(a0 * g0))) / √mLo * a0
      ≤ √((1 + kapP) * K2f B D σ / ellLo + 2 * ((1 + kapP) * √(K2f B D σ * GGf B D σ))) / √mLo * K2f B D σ := by
    have hg0 : 0 ≤ g0 := by
      have := mul_nonneg hρc (convK_nonneg FR (fun m => VSq (B.w D σ) m) NumD1.Glit 3)
      show 0 ≤ 2 * _ + 25 / 2 * a0; positivity
    refine mul_le_mul (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)) ha ha0
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hκ) ellLo_pos.le
    have := Real.sqrt_le_sqrt (mul_le_mul ha hg hg0 hK2n)
    have := mul_le_mul_of_nonneg_left this hκ
    linarith
  have hlin := lin_le (a := K2f B D σ) (g := GGf B D σ) (F := Fm) (κ := kapP) (ℓ := ellLo) (m := mLo) (l := lamP)
    hK2n hGGn (K2f_le_Fm h hσ) hκ ellLo_pos mLo_pos lamP_pos
  have hC0 : (1 + etaP⁻¹) ^ 2 * (dRamp 2 + chiRamp 2) * convDg ρc dW XRamp FR 2 ≤ C0 := by
    unfold C0
    refine mul_le_mul_of_nonneg_left (convDg_mono (rhoT_le _) _ _ _ _) ?_
    have : (0 : ℝ) ≤ dRamp 2 + chiRamp 2 := by simp [dRamp, chiRamp, dR2, chiR2]; norm_num
    positivity
  have hb22 : (0 : ℝ) ≤ b22R := by unfold b22R; norm_num
  have hpre : 0 ≤ (1 + etaP) ^ 2 * (1 + b22R) ^ 3 := by positivity
  calc rampC3 B σ ≤ (1 + etaP) ^ 2 * (1 + b22R) ^ 3 *
          (√((1 + kapP) * a0 / ellLo + 2 * ((1 + kapP) * √(a0 * g0))) / √mLo) * a0
        + (1 + etaP⁻¹) ^ 2 * (dRamp 2 + chiRamp 2) * convDg ρc dW XRamp FR 2 := hc
    _ ≤ (1 + etaP) ^ 2 * (1 + b22R) ^ 3 * (√(1 + kapP) / √mLo * √Fm *
          ((1 / √ellLo + √2 * (3 / 4 * lamP)) * K2f B D σ + √2 * (1 / 4 * (lamP ^ 3)⁻¹) * GGf B D σ)) + C0 := by
        refine add_le_add ?_ hC0
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hS.trans hlin) hpre
    _ = cA * K2f B D σ + cB * GGf B D σ + C0 := by unfold cA cB cW; ring

/-! ### Time integration -/

/-- A pointwise majorant transfers the triple. -/
theorem trB_of_le {γ : ℝ} {f g : ℝ → ℝ} {τ₁ τ' d c s : ℝ} (hle : τ₁ ≤ τ')
    (hfi : IntervalIntegrable f volume τ₁ τ') (hgi : IntervalIntegrable g volume τ₁ τ')
    (hpt : ∀ σ ∈ Icc τ₁ τ', f σ ≤ g σ) (hg : TrBound γ g τ₁ τ' d c s) : TrBound γ f τ₁ τ' d c s := by
  refine ⟨fun τ hτ => ?_, fun τa T hW => ?_⟩
  · have hsub : Icc τ₁ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc le_rfl hτ.2
    have hec : ContinuousOn (fun σ => Real.exp (-(γ * (τ - σ)))) (uIcc τ₁ τ) := by fun_prop
    have i1 := (Time.ii_mono hfi hle hτ.1 hsub).continuousOn_mul hec
    have i2 := (Time.ii_mono hgi hle hτ.1 hsub).continuousOn_mul hec
    refine le_trans ?_ (hg.1 τ hτ)
    unfold damped
    exact intervalIntegral.integral_mono_on hτ.1 i1 i2 fun σ hσ =>
      mul_le_mul_of_nonneg_left (hpt σ (hsub hσ)) (Real.exp_pos _).le
  · have hsub := Time.window_sub hW
    have hT : τa ≤ τa + T := by linarith [hW.2.1]
    refine le_trans ?_ (hg.2 τa T hW)
    exact intervalIntegral.integral_mono_on hT (Time.ii_mono hfi hle hT hsub) (Time.ii_mono hgi hle hT hsub)
      fun σ hσ => hpt σ (hsub hσ)

/-- The constant `C ≥ 0` has the triple `(C/γ, 0, C)`. -/
theorem trB_const {γ C τ₁ τ' : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) : TrBound γ (fun _ => C) τ₁ τ' (C / γ) 0 C := by
  refine ⟨fun τ hτ => ?_, fun τa T _ => ?_⟩
  · have := Toolkit2.exp_window_le (V := fun _ => C) (J := 0) (s := C) hτ.1 hγ hC intervalIntegrable_const
      fun τa T _ _ _ => by simp [mul_comm]
    simpa [damped] using this
  · simp [mul_comm]

theorem K2f_comb (B : BSData) (D : SlowData) (σ : ℝ) : K2f B D σ = (1 + rhoM) * (0 * √(X3 FR (Vf B D σ))
    + (1 + NumD1.Glit 0) * √(X2 FR (Vf B D σ)) + 2 * NumD1.Glit 1 * √(X1 FR (Vf B D σ))
    + NumD1.Glit 2 * √(X0 FR (Vf B D σ))) ^ 2 := by unfold K2f; rw [convK2_comb]

theorem K3f_comb (B : BSData) (D : SlowData) (σ : ℝ) : K3f B D σ = (1 + rhoM) * ((1 + NumD1.Glit 0) * √(X3 FR (Vf B D σ))
    + 3 * NumD1.Glit 1 * √(X2 FR (Vf B D σ)) + 3 * NumD1.Glit 2 * √(X1 FR (Vf B D σ))
    + NumD1.Glit 3 * √(X0 FR (Vf B D σ))) ^ 2 := by unfold K3f; rw [convK3_comb]

/-- The time values `k₂ = (1+ρ_M)convK(FR; Jx)₂`, `k₃`, `gg = 2k₃ + 25/2 k₂`. -/
def k2T (γ : ℝ) : ℝ := (1 + rhoM) * convK FR (Jx γ) NumD1.Glit 2
def k3T (γ : ℝ) : ℝ := (1 + rhoM) * convK FR (Jx γ) NumD1.Glit 3
def ggT (γ : ℝ) : ℝ := 2 * k3T γ + 25 / 2 * k2T γ

theorem K_tr (h : SAHypT S D B τ' N2) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) (hs4 : sm 4 ≤ ρ * (Jm 4 * (1 + kappaJ))) :
    (IntervalIntegrable (K2f B D) volume B.τ₁ τ' ∧ TrBound γ (K2f B D) B.τ₁ τ' (k2T γ) (k2T γ) (ρ * k2T γ)) ∧
    (IntervalIntegrable (K3f B D) volume B.τ₁ τ' ∧ TrBound γ (K3f B D) B.τ₁ τ' (k3T γ) (k3T γ) (ρ * k3T γ)) := by
  have hG := Glit_nonneg
  have := hG 0; have := hG 1; have := hG 2; have := hG 3
  have f0 := FR_nonneg 0; have f1 := FR_nonneg 1; have f2 := FR_nonneg 2; have f3 := FR_nonneg 3
  have hM := rhoM_one_nonneg
  obtain ⟨i2, t2⟩ := tr_comb4 h hγ hρ hs0 hs1 hs2 hs4 f0 f1 f2 f3 (q3 := 0) (q2 := 1 + NumD1.Glit 0)
    (q1 := 2 * NumD1.Glit 1) (q0 := NumD1.Glit 2) le_rfl (by linarith) (by positivity) (hG 2)
  obtain ⟨i3, t3⟩ := tr_comb4 h hγ hρ hs0 hs1 hs2 hs4 f0 f1 f2 f3 (q3 := 1 + NumD1.Glit 0) (q2 := 3 * NumD1.Glit 1)
    (q1 := 3 * NumD1.Glit 2) (q0 := NumD1.Glit 3) (by linarith) (by positivity) (by positivity) (hG 3)
  have e2 : K2f B D = fun σ => (1 + rhoM) * (0 * √(X3 FR (Vf B D σ)) + (1 + NumD1.Glit 0) * √(X2 FR (Vf B D σ))
      + 2 * NumD1.Glit 1 * √(X1 FR (Vf B D σ)) + NumD1.Glit 2 * √(X0 FR (Vf B D σ))) ^ 2 := funext (K2f_comb B D)
  have e3 : K3f B D = fun σ => (1 + rhoM) * ((1 + NumD1.Glit 0) * √(X3 FR (Vf B D σ))
      + 3 * NumD1.Glit 1 * √(X2 FR (Vf B D σ)) + 3 * NumD1.Glit 2 * √(X1 FR (Vf B D σ))
      + NumD1.Glit 3 * √(X0 FR (Vf B D σ))) ^ 2 := funext (K3f_comb B D)
  have d2 : k2T γ = (1 + rhoM) * (0 * √(X3 FR (Jx γ)) + (1 + NumD1.Glit 0) * √(X2 FR (Jx γ))
      + 2 * NumD1.Glit 1 * √(X1 FR (Jx γ)) + NumD1.Glit 2 * √(X0 FR (Jx γ))) ^ 2 := by unfold k2T; rw [convK2_comb]
  have d3 : k3T γ = (1 + rhoM) * ((1 + NumD1.Glit 0) * √(X3 FR (Jx γ)) + 3 * NumD1.Glit 1 * √(X2 FR (Jx γ))
      + 3 * NumD1.Glit 2 * √(X1 FR (Jx γ)) + NumD1.Glit 3 * √(X0 FR (Jx γ))) ^ 2 := by unfold k3T; rw [convK3_comb]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e2]; exact i2.const_mul _
  · rw [e2, d2]; exact trB_mono (trB_smul hM t2) le_rfl le_rfl (le_of_eq (by ring))
  · rw [e3]; exact i3.const_mul _
  · rw [e3, d3]; exact trB_mono (trB_smul hM t3) le_rfl le_rfl (le_of_eq (by ring))

/-- `rampC3` is continuous in time on `[τ₁, τ′]`. -/
theorem rampC3_continuousOn (h : SAHypT S D B τ' N2) : ContinuousOn (rampC3 B) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hmap : MapsTo (fun q : ℝ × ℝ => Real.exp q.2) (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28))
        (Icc (14 : ℝ) 28) := fun q hq => Asm0.exp_maps hq.2
    have hsub : Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28) ⊆ RA B τ' :=
      prod_mono le_rfl (Icc_subset_Icc le_rfl (Real.log_le_log (by norm_num) (by norm_num)))
    have hc : ContinuousOn
        (fun τ => ∫ s in Real.log 14..Real.log 28, NumD1.epsOmY (Real.exp s) * |zeta B τ' 2 (τ, s)| ^ 3)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => NumD1.epsOmY (Real.exp q.2) * |zeta B τ' 2 q| ^ 3) Asm0.log14_le_log28
        ((Asm0.epsOmY_cont.comp (Real.continuous_exp.comp continuous_snd).continuousOn hmap).mul
          ((((zeta_continuousOnR h.toReg hlt 2).mono hsub).abs).pow 3))
    refine hc.congr fun τ hτ => ?_
    unfold rampC3 Asm2.rampC3
    refine intervalIntegral.integral_congr_Ioo_of_le Asm0.log14_le_log28 fun s hs => ?_
    have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) :=
      ⟨hs.1, hs.2.trans_le (Real.log_le_log (by norm_num) (by norm_num))⟩
    simp only [zeta_eqR h.toReg hlt hτ 2 hs']
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

theorem cA_nonneg : 0 ≤ cA := by
  unfold cA cW; have := lamP_pos; have : (0 : ℝ) ≤ b22R := by unfold b22R; norm_num
  have := ellLo_pos; positivity
theorem cB_nonneg : 0 ≤ cB := by
  unfold cB cW; have := lamP_pos; have : (0 : ℝ) ≤ b22R := by unfold b22R; norm_num
  positivity
theorem C0_nonneg : 0 ≤ C0 := by
  unfold C0
  have : (0 : ℝ) ≤ dRamp 2 + chiRamp 2 := by simp [dRamp, chiRamp, dR2, chiR2]; norm_num
  have := Asm0.convDg_nonneg' rhoM_one_nonneg FR 2
  positivity

/-- **The Φ triple, symbolic.** -/
theorem rampC3_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) (hs4 : sm 4 ≤ ρ * (Jm 4 * (1 + kappaJ))) :
    IntervalIntegrable (rampC3 B) volume B.τ₁ τ' ∧
    TrBound γ (rampC3 B) B.τ₁ τ' (cA * k2T γ + cB * ggT γ + C0 / γ) (cA * k2T γ + cB * ggT γ)
      (ρ * (cA * k2T γ + cB * ggT γ) + C0) := by
  obtain ⟨⟨i2, t2⟩, ⟨i3, t3⟩⟩ := K_tr h hγ hρ hs0 hs1 hs2 hs4
  have hle := h.le
  have iG : IntervalIntegrable (GGf B D) volume B.τ₁ τ' := (i3.const_mul 2).add (i2.const_mul (25 / 2))
  have tG : TrBound γ (GGf B D) B.τ₁ τ' (ggT γ) (ggT γ) (ρ * ggT γ) := by
    have := Time.tr_add hle (i3.const_mul 2) (i2.const_mul (25 / 2)) (trB_smul (by norm_num) t3)
      (trB_smul (by norm_num) t2)
    refine trB_mono this (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) <;> (unfold ggT; ring)
  have iM1 := (i2.const_mul cA).add (iG.const_mul cB)
  have tM1 := Time.tr_add hle (i2.const_mul cA) (iG.const_mul cB) (trB_smul cA_nonneg t2) (trB_smul cB_nonneg tG)
  have iC : IntervalIntegrable (fun _ => C0) volume B.τ₁ τ' := intervalIntegrable_const
  have tM := Time.tr_add hle iM1 iC tM1 (trB_const (τ₁ := B.τ₁) (τ' := τ') hγ C0_nonneg)
  have hi : IntervalIntegrable (rampC3 B) volume B.τ₁ τ' := (rampC3_continuousOn h).intervalIntegrable_of_Icc hle
  refine ⟨hi, trB_of_le hle hi (iM1.add iC) (fun σ hσ => rampC3_pt h hN hσ) ?_⟩
  refine trB_mono tM (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.lin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lin_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.rampC3_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampC3_pt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.rampC3_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampC3_tr

end CWFlow.Hairclip.Step3.SA.D1.PW2.D2
