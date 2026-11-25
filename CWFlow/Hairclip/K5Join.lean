import CWFlow.Hairclip.K5JoinCalc
import CWFlow.Hairclip.NormalChartMain
import CWFlow.Hairclip.GraphOpMain
import CWFlow.Hairclip.EnergyV0

/-!
# K5 join: `½ d/dτ V₀² = ⟨v, ζ(Lw + Φ_F + N(w) + M)′⟩_W` for the Lean flow's chart function

Proof of `k5_join_statement` (`K5JoinStatement.lean`) by chaining, with glue only:

1. WP-15 `NormalChart.normalGraphChart`: the chart function `u = chartU X N um up` is `C^∞` on `[ta, tb] × [A, B]`, and
   `GraphOp.NormalGraphChartAt` holds at every interior point with `1 − ku ≠ 0`;
2. WP-16 `GraphOp.wEquation` (which uses WP-14 `rescaledFrame`): at every such point,
   `∂_τ w = Lw + Φ_F + N(w) + M` with `M` taken at `b_graph = −b`;
3. glue (`K5JoinCalc.lean`): on the open rectangle `(ta, tb) × (A, B)` the function `g = ∂ₓ w` has the continuous
   time derivative `g_τ = ∂_τ∂ₓ u − α′ψ̂₃′ − 2αα′ĥ₂′`; by Schwarz `∂_τ∂ₓ u = ∂ₓ∂_τ u`, and since `∂_τ w(τ, ·)` equals
   `Lw + Φ_F + N(w) + M` on the open interval `(A, B)`, `g_τ = ∂ₓ(Lw + Φ_F + N(w) + M)` on `[10.25, 60]`;
4. WP-17 `energyV0_identity_K5` applied to `W = wW`, `ζ = zeta`, `g`, `g_τ`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace K5

open CWFlow.Curve Chart GraphOp NormalChart

/-- **K5 join** (`ei_lemma_v4c_v44.tex:64, 74`). -/
theorem k5_join : k5_join_statement := by
  intro S D I γ hγ t lam xi a b α β X N V A B ta tb τa τb um up hpath hβ hC hJ harc hta htb hA hB hal
  set u := chartU X N um up with hu_def
  obtain ⟨-, hU, -, hchart⟩ := normalGraphChart S _ X N V A B ta tb um up hC hJ harc
  set R : Set (ℝ × ℝ) := Ioo ta tb ×ˢ Ioo A B with hR_def
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hUR : ContDiffOn ℝ ∞ u R := hU.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  -- domains
  have hτI : ∀ τ ∈ Icc τa τb, τ ∈ Ioo ta tb := fun τ hτ => ⟨hta.trans_le hτ.1, hτ.2.trans_lt htb⟩
  have hxI : ∀ x ∈ Icc Step3.xIR0 Step3.xOR1, x ∈ Ioo A B := fun x hx => ⟨hA.trans_le hx.1, hx.2.trans_lt hB⟩
  have hKR : Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1 ⊆ R := fun q hq => ⟨hτI _ hq.1, hxI _ hq.2⟩
  -- the amplitude
  set α' : ℝ → ℝ := fun τ => D.lamt * α τ + β τ with hα'_def
  have hαd : ∀ τ ∈ Icc τa τb, HasDerivAt α (α' τ) τ := fun τ hτ => (hpath τ hτ).2.2.2.2.2
  have hαc : ContinuousOn α (Icc τa τb) := fun τ hτ => (hαd τ hτ).continuousAt.continuousWithinAt
  have hα'c : ContinuousOn α' (Icc τa τb) := (continuousOn_const.mul hαc).add hβ
  have hψd : Differentiable ℝ D.psi3 := D.psi3_contDiff.differentiable (by norm_num)
  have hhd : Differentiable ℝ D.h2 := D.h2_contDiff.differentiable (by norm_num)
  have hψc : Continuous (deriv D.psi3) := D.psi3_contDiff.continuous_deriv (by norm_num)
  have hhc : Continuous (deriv D.h2) := D.h2_contDiff.continuous_deriv (by norm_num)
  -- `g = ∂ₓ w` and its time derivative `g_τ`
  set g : ℝ × ℝ → ℝ := fun q => deriv (wPath D α u q.1) q.2 with hg_def
  set gτ : ℝ × ℝ → ℝ := fun q => fderiv ℝ (fderiv ℝ u) q (1, 0) (0, 1)
    - α' q.1 * deriv D.psi3 q.2 - 2 * α q.1 * α' q.1 * deriv D.h2 q.2 with hgτ_def
  -- `∂ₓ w` on `R`
  have hwx : ∀ τ x, (τ, x) ∈ R → HasDerivAt (wPath D α u τ)
      (fderiv ℝ u (τ, x) (0, 1) - α τ * deriv D.psi3 x - α τ ^ 2 * deriv D.h2 x) x := by
    intro τ x hq
    have h1 := hasDerivAt_x hUR hR hq
    have h2 := ((hψd x).hasDerivAt).const_mul (α τ)
    have h3 := ((hhd x).hasDerivAt).const_mul (α τ ^ 2)
    exact (h1.sub h2).sub h3
  have hg_eq : ∀ τ x, (τ, x) ∈ R →
      g (τ, x) = fderiv ℝ u (τ, x) (0, 1) - α τ * deriv D.psi3 x - α τ ^ 2 * deriv D.h2 x :=
    fun τ x hq => (hwx τ x hq).deriv
  -- `∂_τ w` on `R` (as a derivative in `τ`), for `τ ∈ [τa, τb]`
  have hwt : ∀ τ ∈ Icc τa τb, ∀ y ∈ Ioo A B, HasDerivAt (fun σ => wPath D α u σ y)
      (fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - 2 * α τ * α' τ * D.h2 y) τ := by
    intro τ hτ y hy
    have h1 := hasDerivAt_t hUR hR (show (τ, y) ∈ R from ⟨hτI τ hτ, hy⟩)
    have h2 := (hαd τ hτ).mul_const (D.psi3 y)
    have h3 := ((hαd τ hτ).pow 2).mul_const (D.h2 y)
    have h : HasDerivAt (fun σ => u (σ, y) - α σ * D.psi3 y - α σ ^ 2 * D.h2 y)
        (fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - ((2 : ℕ) : ℝ) * α τ ^ (2 - 1) * α' τ * D.h2 y) τ :=
      (h1.sub h2).sub h3
    refine h.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  -- the `w`-equation (WP-16 with WP-15's chart)
  have hweq : ∀ τ ∈ Icc τa τb, ∀ y ∈ Ioo A B, HasDerivAt (fun σ => wPath D α u σ y)
      (wRHS S D α a (fun σ => -b σ) β u τ y) τ := by
    intro τ hτ y hy
    obtain ⟨htI, hlam, hT, hL, hXi, hα⟩ := hpath τ hτ
    have hc := hchart τ (hτI τ hτ) y hy (hal τ hτ y hy)
    exact wEquation S D I γ hγ t lam xi a b α β u (chartTheta X um up) τ y htI hlam hT hL hXi hα
      (hal τ hτ y hy) hc
  -- identification `g_τ = ∂ₓ(Lw + Φ_F + N(w) + M)` on `[τa, τb] × [10.25, 60]`
  have hkey : ∀ τ ∈ Icc τa τb, ∀ x ∈ Icc Step3.xIR0 Step3.xOR1,
      deriv (wRHS S D α a (fun σ => -b σ) β u τ) x = gτ (τ, x) := by
    intro τ hτ x hx
    have hxAB := hxI x hx
    have hq : (τ, x) ∈ R := ⟨hτI τ hτ, hxAB⟩
    have heq : wRHS S D α a (fun σ => -b σ) β u τ =ᶠ[𝓝 x]
        fun y => fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - 2 * α τ * α' τ * D.h2 y := by
      filter_upwards [isOpen_Ioo.mem_nhds hxAB] with y hy
      exact (hweq τ hτ y hy).unique (hwt τ hτ y hy)
    rw [heq.deriv_eq]
    have h1 := hasDerivAt_x_fderiv hUR hR hq ((1, 0) : ℝ × ℝ)
    have h2 := ((hψd x).hasDerivAt).const_mul (α' τ)
    have h3 := ((hhd x).hasDerivAt).const_mul (2 * α τ * α' τ)
    have hD : HasDerivAt
        (fun y => fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - 2 * α τ * α' τ * D.h2 y)
        (fderiv ℝ (fderiv ℝ u) (τ, x) (0, 1) (1, 0) - α' τ * deriv D.psi3 x
          - 2 * α τ * α' τ * deriv D.h2 x) x := (h1.sub h2).sub h3
    rw [hD.deriv, fderiv2_symm hUR hR hq ((0, 1) : ℝ × ℝ) ((1, 0) : ℝ × ℝ)]
  -- hypotheses of WP-17
  have hW : ContinuousOn Step3.wW (Icc (41 / 4) 60) := continuous_wW.continuousOn
  have hζ : ContinuousOn Step3.zeta (Icc (41 / 4) 60) := continuous_zeta.continuousOn
  have hK' : Icc τa τb ×ˢ Icc (41 / 4 : ℝ) 60 = Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1 := by
    simp [Step3.xIR0, Step3.xOR1]
  have hgc : ContinuousOn g (Icc τa τb ×ˢ Icc (41 / 4) 60) := by
    rw [hK']
    have hf : ContinuousOn (fun q : ℝ × ℝ =>
        fderiv ℝ u q (0, 1) - α q.1 * deriv D.psi3 q.2 - α q.1 ^ 2 * deriv D.h2 q.2)
        (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) := by
      have hα1 : ContinuousOn (fun q : ℝ × ℝ => α q.1) (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) :=
        hαc.comp continuousOn_fst fun q hq => hq.1
      exact (((continuousOn_fderiv_apply hUR hR _).mono hKR).sub
        (hα1.mul (hψc.comp continuous_snd).continuousOn)).sub
        ((hα1.pow 2).mul (hhc.comp continuous_snd).continuousOn)
    exact hf.congr fun q hq => hg_eq q.1 q.2 (hKR hq)
  have hgτc : ContinuousOn gτ (Icc τa τb ×ˢ Icc (41 / 4) 60) := by
    rw [hK']
    have hα1 : ContinuousOn (fun q : ℝ × ℝ => α q.1) (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) :=
      hαc.comp continuousOn_fst fun q hq => hq.1
    have hα2 : ContinuousOn (fun q : ℝ × ℝ => α' q.1) (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) :=
      hα'c.comp continuousOn_fst fun q hq => hq.1
    exact (((continuousOn_fderiv2_apply hUR hR _ _).mono hKR).sub
      (hα2.mul (hψc.comp continuous_snd).continuousOn)).sub
      (((continuousOn_const.mul hα1).mul hα2).mul (hhc.comp continuous_snd).continuousOn)
  have hd : ∀ x ∈ Icc (41 / 4 : ℝ) 60, ∀ τ ∈ Ioo τa τb,
      HasDerivAt (fun s => g (s, x)) (gτ (τ, x)) τ := by
    intro x hx τ hτ
    have hx' : x ∈ Icc Step3.xIR0 Step3.xOR1 := by simpa [Step3.xIR0, Step3.xOR1] using hx
    have hτ' : τ ∈ Icc τa τb := Ioo_subset_Icc_self hτ
    have hq : (τ, x) ∈ R := hKR ⟨hτ', hx'⟩
    have h1 := hasDerivAt_t_fderiv hUR hR hq ((0, 1) : ℝ × ℝ)
    have h2 := (hαd τ hτ').mul_const (deriv D.psi3 x)
    have h3 := ((hαd τ hτ').pow 2).mul_const (deriv D.h2 x)
    have h : HasDerivAt (fun s => fderiv ℝ u (s, x) (0, 1) - α s * deriv D.psi3 x - α s ^ 2 * deriv D.h2 x)
        (fderiv ℝ (fderiv ℝ u) (τ, x) (1, 0) (0, 1) - α' τ * deriv D.psi3 x
          - ((2 : ℕ) : ℝ) * α τ ^ (2 - 1) * α' τ * deriv D.h2 x) τ := (h1.sub h2).sub h3
    have hev : (fun s => g (s, x)) =ᶠ[𝓝 τ]
        fun s => fderiv ℝ u (s, x) (0, 1) - α s * deriv D.psi3 x - α s ^ 2 * deriv D.h2 x := by
      filter_upwards [isOpen_Ioo.mem_nhds (hτI τ hτ')] with s hs
      exact hg_eq s x ⟨hs, hxI x hx'⟩
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) hev
    rw [hgτ_def, show (2 : ℕ) - 1 = 1 from rfl]
    beta_reduce
    push_cast
    ring
  obtain ⟨hE, hEc⟩ := energyV0_identity_K5 Step3.wW Step3.zeta g gτ τa τb hW hζ hgc hgτc hd
  -- translate to `VSq` and `pairRHS`
  have hV : (fun σ => Step3.VSq (wPath D α u σ) 0) = V0sq Step3.wW Step3.zeta g (41 / 4) 60 := by
    funext σ
    simp only [Step3.VSq, V0sq, Step3.vOf, iteratedDeriv_zero, Step3.xIR0, Step3.xOR1, hg_def]
  have hP : ∀ τ ∈ Icc τa τb, pairRHS S D α a (fun σ => -b σ) β u τ =
      V0pair Step3.wW Step3.zeta g gτ (41 / 4) 60 τ := by
    intro τ hτ
    unfold pairRHS V0pair
    rw [show Step3.xIR0 = 41 / 4 from rfl, show Step3.xOR1 = 60 from rfl]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc Step3.xIR0 Step3.xOR1 := by simpa [Step3.xIR0, Step3.xOR1] using hx
    simp only [Step3.vOf, hg_def, hkey τ hτ x hx']
  refine ⟨fun τ hτ => ?_, ?_⟩
  · rw [hV, hP τ hτ]
    exact hE τ hτ
  · exact hEc.congr fun τ hτ => hP τ hτ

/-- **K5 join, graph sign**: `k5_join` with `b_graph = −b`. -/
theorem k5_join_graphSign : k5_join_graphSign_statement := by
  intro S D I γ hγ t lam xi a bg α β X N V A B ta tb τa τb um up hpath hβ hC hJ harc hta htb hA hB hal
  have hpath' : ∀ τ ∈ Icc τa τb, t τ ∈ I ∧ 0 < lam τ ∧ HasDerivAt t (lam τ ^ 4) τ ∧
      HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ ∧ HasDerivAt xi (-(lam τ * (fun σ => -bg σ) τ)) τ ∧
      HasDerivAt α (D.lamt * α τ + β τ) τ := by
    intro τ hτ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpath τ hτ
    exact ⟨h1, h2, h3, h4, by simpa using h5, h6⟩
  have h := k5_join S D I γ hγ t lam xi a (fun σ => -bg σ) α β X N V A B ta tb τa τb um up hpath' hβ
    hC hJ harc hta htb hA hB hal
  simpa using h

/-- info: 'CWFlow.Hairclip.K5.k5_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k5_join

/-- info: 'CWFlow.Hairclip.K5.k5_join_graphSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k5_join_graphSign

end K5

end CWFlow.Hairclip
