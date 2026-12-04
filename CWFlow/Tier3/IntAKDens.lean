import CWFlow.Extension.IntM
import CWFlow.Tier3.ImmTensorsAKComp
import CWFlow.AK.Flow
import CWFlow.AK.Manifold

/-!
# Natural densities of immersions into an almost Kähler target (P14b, part 1)

The `N`-valued version of tier 1's `IsNatDens` (`Extension/IntM.lean`).

* `IsNatDensAK dens`: `dens d X x` (data `d`, chart expression `X : ℝⁿ → ℝ^ι`) is local, continuous,
  transforms with `|det Dτ|` under a change of domain chart and is invariant under a change of target chart
  (`IsPullback`). Instances: `isNatDensAK_eDensH k`, `isNatDensAK_volH` (from P14a).
* `densAtAK A dens F σ x`: the density at `x` read in the chart of `N` at the image point `F (σ x)`.
* `densAtAK_eq_chart`: along a parametrization it equals the density read in ANY chart of `N` containing the
  image; hence `continuousOn_densAtAK`, and `densAtAK_param_comp` (change of domain chart).
* `ia_isLagH_param`: the chart expression of a Lagrangian immersion along an `IsParam` is `IsLagH`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity of `ℝⁿ`, as the identification of the model space of `M` with `ℝⁿ` used by `IntM`. -/
noncomputable abbrev ide (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.refl ℝ _

/-! ### Congruence for the tensors of P14a -/

section congr

variable {d : AKData ι} {X X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
  {x : EuclideanSpace ℝ (Fin n)}

theorem gamH_congr (h : X =ᶠ[𝓝 x] X') : gamH d X x = gamH d X' x := by
  unfold gamH
  simp only [gH_congr h, BH_congr h, dXi_congr h, h.eq_of_nhds]

theorem cHZ_congr (h : X =ᶠ[𝓝 x] X') : cHZ d X x = cHZ d X' x := by
  ext I
  simp only [cHZ, PiLp.toLp_apply]
  rw [CH_congr h]

theorem SXH_congr_ev : ∀ (k : ℕ) {x : EuclideanSpace ℝ (Fin n)}, X =ᶠ[𝓝 x] X' →
    SXH d X k =ᶠ[𝓝 x] SXH d X' k
  | 0, _, h => by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact cHZ_congr hy
  | k + 1, _, h => by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [SXH_succ, SXH_succ, (SXH_congr_ev k hy).fderiv_eq, (SXH_congr_ev k hy).eq_of_nhds,
      gamH_congr hy]

theorem eDensH_congr (h : X =ᶠ[𝓝 x] X') (k : ℕ) : eDensH d X k x = eDensH d X' k x := by
  unfold eDensH
  rw [show ginvZH d X x = ginvZH d X' x by simp only [ginvZH_eq, gH_congr h],
    (SXH_congr_ev k h).eq_of_nhds, volH_congr h]

end congr

/-! ### Natural densities -/

/-- A natural density `dens d X x` of a chart expression `X : ℝⁿ → ℝ^ι` of a Lagrangian immersion in the
almost Kähler data `d`: local, transforming with `|det Dτ|` under a change of domain chart, invariant under a
change of target chart, continuous. The partition-of-unity factor is kept outside (see `intAK`). -/
structure IsNatDensAK
    (dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop where
  loc : ∀ (d : AKData ι) (X X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)), X =ᶠ[𝓝 x] X' → dens d X x = dens d X' x
  nat : ∀ (d : AKData ι) (O : Set (EuclideanSpace ℝ ι)) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (Ω U : Set (EuclideanSpace ℝ (Fin n))) (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)), IsAK d O → IsLagH d X Ω → (∀ x ∈ Ω, X x ∈ O) → IsOpen U →
    ContDiffOn ℝ ∞ τ U → (∀ y ∈ U, τ y ∈ Ω) → (∀ y ∈ U, (jacM τ y).det ≠ 0) → z ∈ U →
    dens d (X ∘ τ) z = dens d X (τ z) * |(jacM τ z).det|
  target : ∀ (d d' : AKData ι) (O O' : Set (EuclideanSpace ℝ ι)) (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)), IsAK d O → IsAK d' O' → ContDiffOn ℝ ∞ T O → (∀ y ∈ O, T y ∈ O') →
    IsPullback d d' T O → (∀ y ∈ O, ∃ B : Matrix ι ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1) →
    IsLagH d X Ω → (∀ y ∈ Ω, X y ∈ O) → x ∈ Ω → dens d' (T ∘ X) x = dens d X x
  cont : ∀ (d : AKData ι) (O : Set (EuclideanSpace ℝ ι)) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (Ω : Set (EuclideanSpace ℝ (Fin n))), IsAK d O → IsLagH d X Ω → (∀ x ∈ Ω, X x ∈ O) →
    ContinuousOn (dens d X) Ω

theorem isNatDensAK_eDensH (k : ℕ) : IsNatDensAK (n := n) (ι := ι) (fun d X => eDensH d X k) where
  loc d X X' x h := eDensH_congr h k
  nat d O X Ω U τ z hd hX hXO hU hτ hmaps hdet hz :=
    eDensH_comp hd hX hXO hU hτ hmaps hdet k hz
  target d d' O O' T X Ω x hd hd' hT hTO hpb hinv hX hXO hx :=
    eDensH_target hd hd' hT hTO hpb hinv hX.isOpen hX.smooth hXO k hx
  cont d O X Ω hd hX hXO := (contDiffOn_eDensH hd hX hXO k).continuousOn

theorem isNatDensAK_volH : IsNatDensAK (n := n) (ι := ι) (fun d X => volH d X) where
  loc d X X' x h := volH_congr h
  nat d O X Ω U τ z hd hX hXO hU hτ hmaps hdet hz := by
    rw [volH_comp hX hU hτ hmaps hz, mul_comm]; rfl
  target d d' O O' T X Ω x hd hd' hT hTO hpb hinv hX hXO hx := by
    unfold volH
    rw [gH_target hd.isOpen hT hpb hX.isOpen hX.smooth hXO hx]
  cont d O X Ω hd hX hXO := (contDiffOn_volH hd hX hXO).continuousOn

/-! ### Charts of `N` and reading a density in a chart at the image point -/

section param

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

theorem chartInv_ide (z : M) : chartInv (ide n) z = (chart (EuclideanSpace ℝ (Fin n)) z).symm := rfl

theorem chartFwd_ide (z p : M) : chartFwd (ide n) z p = chart (EuclideanSpace ℝ (Fin n)) z p := rfl

theorem chartDomE_ide (z : M) : chartDomE (ide n) z = (chart (EuclideanSpace ℝ (Fin n)) z).target := rfl

/-- The density at `x`, read in the chart of `N` at the image point `F (σ x)`. -/
noncomputable def densAtAK (A : AKMfd ι N)
    (dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : M → N) (σ : EuclideanSpace ℝ (Fin n) → M) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dens (A.d (F (σ x))) (chart (EuclideanSpace ℝ ι) (F (σ x)) ∘ F ∘ σ) x

/-- The part of `B` mapped by `F ∘ σ` into the chart source of `p`. -/
def pieceSet (B : Set (EuclideanSpace ℝ (Fin n))) (σ : EuclideanSpace ℝ (Fin n) → M) (F : M → N) (p : N) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  B ∩ (F ∘ σ) ⁻¹' (chart (EuclideanSpace ℝ ι) p).source

variable {A : AKMfd ι N} {F : M → N} {B : Set (EuclideanSpace ℝ (Fin n))}
  {σ : EuclideanSpace ℝ (Fin n) → M}

theorem isOpen_pieceSet (hF : Continuous F) (hσ : IsParam (ide n) B σ) (p : N) :
    IsOpen (pieceSet (ι := ι) B σ F p) :=
  (hF.comp_continuousOn hσ.cont).isOpen_inter_preimage hσ.isOpen (isOpen_extChartAt_source p)

/-! #### `IsLagH` along a parametrization -/

theorem ia_isLagH_comp {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : IsLagH d X Ω) (hU : IsOpen U) (hτ : ContDiffOn ℝ ∞ τ U) (hmaps : ∀ z ∈ U, τ z ∈ Ω)
    (hdet : ∀ z ∈ U, (jacM τ z).det ≠ 0) : IsLagH d (X ∘ τ) U where
  isOpen := hU
  smooth := hX.smooth.comp hτ hmaps
  inj z hz := by
    have hXd : DifferentiableAt ℝ X (τ z) :=
      (hX.smooth.contDiffAt (hX.isOpen.mem_nhds (hmaps z hz))).differentiableAt (by simp)
    have hτd : DifferentiableAt ℝ τ z := (hτ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_comp z hXd hτd, ContinuousLinearMap.coe_comp]
    exact (hX.inj _ (hmaps z hz)).comp (ir_inj_tau (hdet z hz))
  lag z hz a b := by
    have hτi : Function.Injective (fderiv ℝ τ z) := ir_inj_tau (hdet z hz)
    simp only [Function.comp_apply, dXi_comp hX.isOpen hX.smooth hU hτ hmaps hz]
    calc ∑ k, ∑ l, d.om (X (τ z)) k l * (∑ c, jacW τ z c a * dXi X (τ z) c k) *
          (∑ c, jacW τ z c b * dXi X (τ z) c l)
        = ∑ c', ∑ c, jacW τ z c a * jacW τ z c' b *
            ∑ k, ∑ l, d.om (X (τ z)) k l * dXi X (τ z) c k * dXi X (τ z) c' l := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [iv_swap22]
          refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = 0 := by simp [hX.lag (τ z) (hmaps z hz)]

theorem ia_isLagH_of_local {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (h : ∀ y ∈ U, ∃ X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι,
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsLagH d X' V ∧ y ∈ V ∧ X =ᶠ[𝓝 y] X') :
    IsLagH d X U where
  isOpen := hU
  smooth y hy := by
    obtain ⟨X', V, hX', hyV, he⟩ := h y hy
    exact ((hX'.smooth.contDiffAt (hX'.isOpen.mem_nhds hyV)).congr_of_eventuallyEq he).contDiffWithinAt
  inj y hy := by
    obtain ⟨X', V, hX', hyV, he⟩ := h y hy
    rw [he.fderiv_eq]
    exact hX'.inj y hyV
  lag y hy a b := by
    obtain ⟨X', V, hX', hyV, he⟩ := h y hy
    rw [dXi_congr he, he.eq_of_nhds]
    exact hX'.lag y hyV a b

theorem ia_isLagH_mono {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (hX : IsLagH d X Ω) (hΩ' : IsOpen Ω') (h : Ω' ⊆ Ω) :
    IsLagH d X Ω' where
  isOpen := hΩ'
  smooth := hX.smooth.mono h
  inj x hx := hX.inj x (h hx)
  lag x hx := hX.lag x (h hx)

/-- The chart expression `chart p ∘ F ∘ σ` of a Lagrangian immersion along a parametrization of an open
subset of `M` is a Lagrangian immersion on the part of `B` mapped into the chart of `p`. -/
theorem ia_isLagH_param (hF : IsLagImmAK (n := n) A F) (hσ : IsParam (ide n) B σ) (p : N) :
    IsLagH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) (pieceSet (ι := ι) B σ F p) := by
  refine ia_isLagH_of_local (isOpen_pieceSet hF.continuous hσ p) fun y hy => ?_
  set z : M := σ y with hz
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := chartFwd (ide n) z ∘ σ with hτ
  set V : Set (EuclideanSpace ℝ (Fin n)) :=
    (B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) ∩
      (F ∘ σ) ⁻¹' (chart (EuclideanSpace ℝ ι) p).source with hV
  have hVo : IsOpen V :=
    ((hF.continuous.comp_continuousOn hσ.cont).mono Set.inter_subset_left).isOpen_inter_preimage
      (im_isOpen_W (ide n) hσ z) (isOpen_extChartAt_source p)
  have hyW : y ∈ B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source :=
    im_mem_W (E := EuclideanSpace ℝ (Fin n)) (σ := σ) hy.1
  have hyV : y ∈ V := ⟨hyW, hy.2⟩
  have hLag : IsLagH (A.d p) (chartMap (n := n) F z p ∘ τ) V := by
    refine ia_isLagH_comp (hF.lag z p) hVo (hσ.trans_smooth z |>.mono Set.inter_subset_left) ?_ ?_
    · intro w hw
      refine ⟨im_chartFwd_mem (ide n) hw.1.2, ?_⟩
      show F ((chart (EuclideanSpace ℝ (Fin n)) z).symm (chartFwd (ide n) z (σ w))) ∈
        (chart (EuclideanSpace ℝ ι) p).source
      rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hw.1.2]
      exact hw.2
    · intro w hw
      exact hσ.trans_det z w hw.1
  refine ⟨_, V, hLag, hyV, ?_⟩
  filter_upwards [hVo.mem_nhds hyV] with w hw
  show chart (EuclideanSpace ℝ ι) p (F (σ w)) =
    chart (EuclideanSpace ℝ ι) p (F ((chart (EuclideanSpace ℝ (Fin n)) z).symm (chartFwd (ide n) z (σ w))))
  rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hw.1.2]

/-! #### Invertibility of the Jacobian of a transition -/

theorem ia_hinv {d d' : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hd : IsAK d O) (hpb : IsPullback d d' T O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) :
    ∃ B : Matrix ι ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1 := by
  have h1 := (hpb y hy).1
  have hpos := (hd.h_pos y hy).det_pos
  have hdet : IsUnit (jacW T y).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at hpos
    simp at hpos
  exact ⟨(jacW T y)⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩

/-! #### Reading in any chart -/

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- **Chart independence.** Along a parametrization, `densAtAK` equals the density read in any fixed chart of `N`
containing the image point. -/
theorem densAtAK_eq_chart
    {dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hdens : IsNatDensAK dens) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hσ : IsParam (ide n) B σ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ B) {p : N}
    (hp : F (σ x) ∈ (chart (EuclideanSpace ℝ ι) p).source) :
    densAtAK A dens F σ x = dens (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) x := by
  set q : N := F (σ x) with hq
  set Ω : Set (EuclideanSpace ℝ (Fin n)) :=
    pieceSet (ι := ι) B σ F p ∩ (F ∘ σ) ⁻¹' (chart (EuclideanSpace ℝ ι) q).source with hΩ
  have hFσ : ContinuousOn (F ∘ σ) B := hF.continuous.comp_continuousOn hσ.cont
  have hΩo : IsOpen Ω :=
    (hFσ.mono Set.inter_subset_left).isOpen_inter_preimage (isOpen_pieceSet hF.continuous hσ p)
      (isOpen_extChartAt_source q)
  have hxΩ : x ∈ Ω := ⟨⟨hx, hp⟩, mem_extChartAt_source q⟩
  have hXp : IsLagH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) Ω :=
    ia_isLagH_mono (ia_isLagH_param hF hσ p) hΩo Set.inter_subset_left
  have hOo : IsOpen (overlap (EuclideanSpace ℝ ι) p q) := isOpen_overlap p q
  have hAKp : IsAK (A.d p) (overlap (EuclideanSpace ℝ ι) p q) :=
    cd_isAK_mono (hA.isAK p) hOo Set.inter_subset_left
  have hXO : ∀ y ∈ Ω, (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) y ∈ overlap (EuclideanSpace ℝ ι) p q := by
    intro y hy
    refine ⟨(chart (EuclideanSpace ℝ ι) p).map_source hy.1.2, ?_⟩
    show (chart (EuclideanSpace ℝ ι) p).symm (chart (EuclideanSpace ℝ ι) p (F (σ y))) ∈
      (chart (EuclideanSpace ℝ ι) q).source
    rw [(chart (EuclideanSpace ℝ ι) p).left_inv (x := F (σ y)) hy.1.2]
    exact hy.2
  have hev : (chart (EuclideanSpace ℝ ι) q ∘ F ∘ σ) =ᶠ[𝓝 x]
      (transition (EuclideanSpace ℝ ι) p q ∘ (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ)) := by
    filter_upwards [hΩo.mem_nhds hxΩ] with y hy
    show chart (EuclideanSpace ℝ ι) q (F (σ y)) =
      chart (EuclideanSpace ℝ ι) q ((chart (EuclideanSpace ℝ ι) p).symm
        (chart (EuclideanSpace ℝ ι) p (F (σ y))))
    rw [(chart (EuclideanSpace ℝ ι) p).left_inv (x := F (σ y)) hy.1.2]
  unfold densAtAK
  rw [hdens.loc _ _ _ x hev]
  exact hdens.target (A.d p) (A.d q) _ _ _ _ Ω x hAKp (hA.isAK q) (contDiffOn_transition p q)
    (fun y hy => (chart (EuclideanSpace ℝ ι) q).map_source hy.2) (hA.compat p q)
    (fun y hy => ia_hinv hAKp (hA.compat p q) hy) hXp hXO hxΩ

end param

/-- info: 'CWFlow.AK.densAtAK_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms densAtAK_eq_chart

/-- info: 'CWFlow.AK.isNatDensAK_eDensH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isNatDensAK_eDensH

/-- info: 'CWFlow.AK.isNatDensAK_volH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isNatDensAK_volH

/-- info: 'CWFlow.AK.ia_isLagH_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ia_isLagH_param

end CWFlow.AK
