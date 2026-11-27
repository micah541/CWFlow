import CWFlow.Hairclip.EI.ModTables

/-!
# WP-21b, part 3: the modulation part of `v_τ` along `x`, split into `T₈ … T₁₂`

`ei_lemma_v4c_v44.tex:63–71`. For the state `w` of the `E_I` lemma (`EIReg`, `EIBox`, the `kU` fields and
`EIArith`), at every `x ∈ [10.25, 60]`:
`ζ M′ = t8 + t9 + t10 + t11 + t12` (`mod_split`), with `M = MAt S D α a b β u`, `u = u₀ + w`, and

* `t8 = T₈ = a[qv′ + (q′ − 1)v] + b[cos θ v′ − k sin θ v]` (`q′ = 1 + kp`);
* `t9 = T₉ = −ζ′(aQ_u + bC_u)g`, `Q_u = q/(1 − ku)`, `C_u = cos θ/(1 − ku)`;
* `t10 = T₁₀ = ζ(aA₁(u₀)′ + bB₁(u₀)′)` (the derivative as in the field `NAB`);
* `t11 = T₁₁ = −βζ(ψ̂₃′ + 2αĥ₂′) − aζψ₁′ − bζψ₂′` (`ψ₁ = p`; the derivatives as in `NP3`, `NH2`, `NP12`);
* `t12 = T₁₂ = a[(δQ)′v + δQ v′ + ζE_A′w + E_Av] + b[(δC)′v + δC v′ + ζE_B′w + E_Bv]`, with `(δQ)′, E_A′` the
  zone-table expressions `DdQ`, `DEA` of `EIS/Defs.lean` at `U₀ = u₀ + w`, `U₁ = u₀′ + w′`.

The non-vanishing of `1 − ku` and `1 − ku₀` comes from `EIS.kuBox_of`, `EIS.kuZero_of` (RC1 E-2).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

section pieces

variable (S : Shrinker) (D : SlowData) (α a b β : ℝ) (w : ℝ → ℝ)

/-- `U = u₀ + w`, `U′`, `U″` at `x` (as numbers). -/
def U0x (x : ℝ) : ℝ := u0 D α x + w x
/-- `U′ = u₀′ + w′`. -/
def U1x (x : ℝ) : ℝ := deriv (u0 D α) x + deriv w x
/-- `U″ = u₀″ + w″`. -/
def U2x (x : ℝ) : ℝ := iteratedDeriv 2 (u0 D α) x + iteratedDeriv 2 w x

/-- `T₈` along `x`. -/
def t8 (x : ℝ) : ℝ :=
  T8f a b (S.q x) (S.k x) (S.p x) (cosTh S x) (sinTh S x) (vOf w x) (deriv (vOf w) x)

/-- `T₉` along `x`. -/
def t9 (x : ℝ) : ℝ := T9f a b (S.q x) (cosTh S x) (1 - S.k x * uOf D α w x) (zj 1 x) (deriv w x)

/-- `x ↦ A₁(u₀)(x)`. -/
def A1u0 (y : ℝ) : ℝ := A1 (S.k y) (S.q y) (u0 D α y) (deriv (u0 D α) y)
/-- `x ↦ B₁(u₀)(x)`. -/
def B1u0 (y : ℝ) : ℝ := B1 (S.k y) (cosTh S y) (u0 D α y) (deriv (u0 D α) y)

/-- `T₁₀` along `x`. -/
def t10 (x : ℝ) : ℝ := zeta x * (a * deriv (A1u0 S D α) x + b * deriv (B1u0 S D α) x)

/-- `T₁₁` along `x`. -/
def t11 (x : ℝ) : ℝ :=
  zeta x * (-(β * deriv D.psi3 x) - 2 * α * β * deriv D.h2 x - a * deriv S.p x - b * deriv (psi2 S) x)

/-- `(δQ)′` along `x`. -/
def dQ1x (x : ℝ) : ℝ := DdQ (S.k x) (S.m x) (S.p x) (S.q x) (U0x D α w x) (U1x D α w x)
/-- `(δC)′` along `x`. -/
def dC1x (x : ℝ) : ℝ := DdC (S.k x) (S.m x) (cosTh S x) (sinTh S x) (U0x D α w x) (U1x D α w x)
/-- `E_A′` along `x` (zone-table form). -/
def EA1x (x : ℝ) : ℝ :=
  DEA (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) (S.k x) (S.m x) (S.p x) (S.q x) (U0x D α w x)
    (U1x D α w x) (u0 D α x)
/-- `E_B′` along `x` (zone-table form). -/
def EB1x (x : ℝ) : ℝ :=
  DEB (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) (S.k x) (S.m x) (cosTh S x) (sinTh S x) (U0x D α w x)
    (U1x D α w x) (u0 D α x)

/-- `T₁₂` along `x`. -/
def t12 (x : ℝ) : ℝ :=
  a * (dQ1x S D α w x * vOf w x + dQf (S.k x) (S.q x) (U0x D α w x) * deriv (vOf w) x
      + zeta x * EA1x S D α w x * w x + EAf (deriv (u0 D α) x) (S.q x) (S.k x) (U0x D α w x) (u0 D α x) * vOf w x)
    + b * (dC1x S D α w x * vOf w x + dCf (S.k x) (cosTh S x) (U0x D α w x) * deriv (vOf w) x
      + zeta x * EB1x S D α w x * w x
      + EBf (deriv (u0 D α) x) (cosTh S x) (S.k x) (U0x D α w x) (u0 D α x) * vOf w x)

end pieces

/-! ### Non-vanishing of `1 − ku`, `1 − ku₀` on `[10.25, 60]` -/

section nonvan

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

theorem al_ne (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) :
    1 - S.k x * uOf D α w x ≠ 0 := by
  have h := kuBox_of hT hA hb x hx
  intro h0
  have : S.k x * uOf D α w x = 1 := by linarith
  rw [this] at h; norm_num at h

theorem al0_ne (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) :
    1 - S.k x * u0 D α x ≠ 0 :=
  kuZero_of hT hA hb.Ba hx

end nonvan

/-! ### Derivatives along `x` -/

section derivs

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ}

theorem uOf_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    HasDerivAt (uOf D α w) (U1x D α w x) x :=
  (u0_hasDerivAt D α x).add (w_hasDerivAt hr hx)

theorem deriv_uOf_eventually (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    deriv (uOf D α w) =ᶠ[nhds x] fun y => U1x D α w y :=
  Filter.eventually_of_mem (isOpen_Ow.mem_nhds hx) fun y hy => (uOf_hasDerivAt hr hy).deriv

theorem uOf1_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    HasDerivAt (deriv (uOf D α w)) (U2x D α w x) x := by
  have h : HasDerivAt (fun y => U1x D α w y) (U2x D α w x) x :=
    (u01_hasDerivAt D α x).add (w1_hasDerivAt hr hx)
  exact h.congr_of_eventuallyEq (deriv_uOf_eventually hr hx)

theorem psi3_hasDerivAt (D : SlowData) (x : ℝ) : HasDerivAt D.psi3 (deriv D.psi3 x) x :=
  ((D.psi3_contDiff.differentiable (by norm_num)) x).hasDerivAt

theorem h2_hasDerivAt (D : SlowData) (x : ℝ) : HasDerivAt D.h2 (deriv D.h2 x) x :=
  ((D.h2_contDiff.differentiable (by norm_num)) x).hasDerivAt

theorem p_hasDerivAt' (S : Shrinker) (x : ℝ) : HasDerivAt S.p (deriv S.p x) x :=
  (Fr.hasDerivAt_p S x).differentiableAt.hasDerivAt

theorem psi2_hasDerivAt' (S : Shrinker) (x : ℝ) : HasDerivAt (psi2 S) (deriv (psi2 S) x) x :=
  (hasDerivAt_psi2 S x).differentiableAt.hasDerivAt

/-- **`M′` along `x`**, with `A₁(u)′`, `B₁(u)′` written out (`A1d`, `B1d`). -/
theorem hasDerivAt_MAt (hr : EIReg D B w) (a b β : ℝ) {x : ℝ} (hx : x ∈ Ow)
    (hal : 1 - S.k x * uOf D α w x ≠ 0) :
    HasDerivAt (MAt S D α a b β (uOf D α w))
      (-(β * deriv D.psi3 x) - 2 * α * β * deriv D.h2 x - a * deriv S.p x - b * deriv (psi2 S) x
        + a * A1d (S.k x) (S.m x) (S.p x) (S.q x) (uOf D α w x) (U1x D α w x) (U2x D α w x)
        + b * B1d (S.k x) (S.m x) (cosTh S x) (sinTh S x) (uOf D α w x) (U1x D α w x) (U2x D α w x)) x := by
  have hU := uOf_hasDerivAt (α := α) hr hx
  have hU' : HasDerivAt (uOf D α w) (deriv (uOf D α w) x) x := by rw [hU.deriv]; exact hU
  have hA := hasDerivAt_A1comp S hU' (uOf1_hasDerivAt hr hx) hal
  have hB := hasDerivAt_B1comp S hU' (uOf1_hasDerivAt hr hx) hal
  rw [hU.deriv] at hA hB
  have h := (((((psi3_hasDerivAt D x).const_mul (-β)).sub ((h2_hasDerivAt D x).const_mul (2 * α * β))).sub
    ((p_hasDerivAt' S x).const_mul a)).sub ((psi2_hasDerivAt' S x).const_mul b)).add (hA.const_mul a)
    |>.add (hB.const_mul b)
  unfold MAt
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_A1u0 (S : Shrinker) (D : SlowData) (α : ℝ) {x : ℝ} (hal : 1 - S.k x * u0 D α x ≠ 0) :
    HasDerivAt (A1u0 S D α)
      (A1d (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x) (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x)) x :=
  hasDerivAt_A1comp S (u0_hasDerivAt D α x) (u01_hasDerivAt D α x) hal

theorem hasDerivAt_B1u0 (S : Shrinker) (D : SlowData) (α : ℝ) {x : ℝ} (hal : 1 - S.k x * u0 D α x ≠ 0) :
    HasDerivAt (B1u0 S D α)
      (B1d (S.k x) (S.m x) (cosTh S x) (sinTh S x) (u0 D α x) (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x)) x :=
  hasDerivAt_B1comp S (u0_hasDerivAt D α x) (u01_hasDerivAt D α x) hal

end derivs

/-! ### The split -/

/-- **`ζ M′ = T₈ + T₉ + T₁₀ + T₁₁ + T₁₂`** at every `x ∈ [10.25, 60]` (`ei:65–71`). -/
theorem mod_split {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}
    (hr : EIReg D B w) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (a b β : ℝ) {x : ℝ}
    (hx : x ∈ Icc xIR0 xOR1) :
    zeta x * deriv (MAt S D α a b β (uOf D α w)) x
      = t8 S a b w x + t9 S D α a b w x + t10 S D α a b x + t11 S D α a b β x + t12 S D α a b w x := by
  have hO := Icc_sub_Ow hx
  have hal := al_ne hT hA hb hx
  have hal0 := al0_ne hT hA hb hx
  have hal' : 1 - S.k x * (u0 D α x + w x) ≠ 0 := hal
  rw [(hasDerivAt_MAt hr a b β hO hal).deriv]
  unfold t8 t9 t10 t11 t12 dQ1x dC1x EA1x EB1x
  rw [(hasDerivAt_A1u0 S D α hal0).deriv, (hasDerivAt_B1u0 S D α hal0).deriv, deriv_v hr hO,
    DdQ_eq (by unfold U0x; exact hal'), DdC_eq (by unfold U0x; exact hal'),
    DEA_eq (by unfold U0x; exact hal') hal0, DEB_eq (by unfold U0x; exact hal') hal0]
  have hid := mod_identity (zeta x) (zj 1 x) (S.k x) (S.m x) (S.p x) (S.q x) (cosTh S x) (sinTh S x)
    (u0 D α x) (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) (w x) (deriv w x) (iteratedDeriv 2 w x) a b hal' hal0
  simp only [vOf, U0x, U1x, U2x, uOf] at hid ⊢
  linear_combination hid

end CWFlow.Hairclip.EIMod
