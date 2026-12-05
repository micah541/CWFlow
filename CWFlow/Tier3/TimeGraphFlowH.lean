import CWFlow.Tier3.TimeGraphH
import CWFlow.Extension.TimeGraphFlow
import CWFlow.AK.Decomp
import CWFlow.AK.PotJet

/-!
# The time graph function solves `∂ₜφ = κ · potH` in Darboux data (tier 3, P14j)

Variable-`h` version of `Extension/TimeGraphFlow.lean`. Let `Y_t` be a smooth family of Lagrangian immersions
(`IsLagH d`) of a ball into Darboux data `d` (`IsDarboux d O`), moving by `∂ₜY = κ • velH d Y_t`, and a graph
over the horizontal plane at `t₀`. Then (`exists_time_graph_flowH`) for `t` near `t₀`,
`Y_t ∘ ξ_t = y₀ + graphH φ_t` and `∂ₜ φ(t, x) = κ * potH d Y_t (ξ(t, x))` exactly (after normalizing
`φ` by a function of `t`). By `potH_comp` this is `κ * potH d (y₀ + graphH φ_t) x` (`PotReparamH`).

New ingredients compared to tier 1: `tfh_Jinner_velH` (`⟪J0 DX u, velH⟫ = d pot (u)`, from the normal coefficient
of `velH`), smoothness of `potH` in a family over an open set (`tfh_contDiffOn_potH_family`), and the
step `tfh_step1`, where the flat pairing `⟪J·, ·⟫` is replaced by `ω_can = ⟪J0 ·, ·⟫`.
-/

open Set Metric Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace Matrix

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### Algebra at a point -/

theorem J0_skew (u w : 𝕎) : ⟪J0 u, w⟫ = -⟪u, J0 w⟫ := by
  have h : w = -J0 (J0 w) := by rw [J0_J0, neg_neg]
  conv_lhs => rw [h]
  rw [inner_neg_right, J0_inner]

theorem tfh_ginv_inj {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} {X : 𝔼 → 𝕎} {U : Set 𝔼} {x : 𝔼}
    (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U)
    {u w : Fin n → ℝ} (h : (gH d X x)⁻¹ *ᵥ u = (gH d X x)⁻¹ *ᵥ w) : u = w := by
  obtain ⟨-, -, -, v4⟩ := dc_vec_at hd hX hXO hx
  rw [← dc_gH d X x] at v4
  have hli : Function.LeftInverse (gH d X x)⁻¹.mulVec (gH d X x).mulVec := fun c => v4 c
  have hu : IsUnit (gH d X x) := Matrix.mulVec_injective_iff_isUnit.1 hli.injective
  have hGG : gH d X x * (gH d X x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have e : ∀ z, gH d X x *ᵥ ((gH d X x)⁻¹ *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]
  rw [← e u, h, e w]

/-- `ω_can(DX u, velH) = d pot (u)`. -/
theorem tfh_Jinner_velH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {X : 𝔼 → 𝕎}
    {U : Set 𝔼} (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) {x : 𝔼} (hx : x ∈ U) (v : 𝔼) :
    ⟪J0 (fderiv ℝ X x v), velH d X x⟫ = fderiv ℝ (potH d X) x v := by
  have hn := normCoef_velH hd.toIsAK hX hXO hx
  unfold normCoef at hn
  rw [dc_sum_ebn2, dc_sum_ebn2] at hn
  have hfun := congrArg WithLp.ofLp hn
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hfun
  have hu := tfh_ginv_inj hd.toIsAK hX hXO hx
    (u := fun b => ∑ k, ∑ l, d.om (X x) k l * dXi X x b k * velH d X x l)
    (w := fun b => fderiv ℝ (potH d X) x (ebn b)) (by
      funext a
      have h1 := congrFun hfun a
      simp only [Matrix.mulVec, dotProduct]
      exact h1)
  have hb : ∀ b, ⟪J0 (fderiv ℝ X x (ebn b)), velH d X x⟫ = fderiv ℝ (potH d X) x (ebn b) := by
    intro b
    have := congrFun hu b
    rw [hd.om_can _ (hXO x hx)] at this
    rw [inner_J0]
    exact this
  have hv : v = ∑ b, v b • ebn b := cd_expand v
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, sum_inner, inner_smul_left, hb, smul_eq_mul, conj_trivial]

/-! ### Smoothness of `potH` in a family over an open set -/

theorem tfh_slice_iter {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {w : ℝ × 𝔼 → W}
    {S : Set (ℝ × 𝔼)} (hS : IsOpen S) (hw : ContDiffOn ℝ ∞ w S) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => iteratedFDeriv ℝ k (fun z => w (p.1, z)) p.2) S := by
  induction k with
  | zero =>
    have h : ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => (continuousMultilinearCurryFin0 ℝ 𝔼 W).symm (w p)) S :=
      (continuousMultilinearCurryFin0 ℝ 𝔼 W).symm.contDiff.comp_contDiffOn hw
    refine h.congr fun p hp => ?_
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  | succ k ih =>
    have h := tf_sd_smooth hS
      (F := fun p : ℝ × 𝔼 => iteratedFDeriv ℝ k (fun z => w (p.1, z)) p.2) ih
    have h2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => 𝔼) W).symm.contDiff.comp_contDiffOn h
    refine h2.congr fun p hp => ?_
    rw [iteratedFDeriv_succ_eq_comp_left]
    rfl

theorem tfh_contDiffOn_potH_family {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O)
    {S : Set (ℝ × 𝔼)} (hS : IsOpen S) {w : ℝ × 𝔼 → 𝕎} (hw : ContDiffOn ℝ ∞ w S)
    (hL : ∀ p ∈ S, ∃ Ω : Set 𝔼, IsLagH d (fun z => w (p.1, z)) Ω ∧ (∀ x ∈ Ω, w (p.1, x) ∈ O) ∧
      p.2 ∈ Ω) :
    ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => potH d (fun z => w (p.1, z)) p.2) S := by
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => jet2 (fun z => w (p.1, z)) p.2) S :=
    (hw.congr fun p _ => rfl).prodMk
      ((tfh_slice_iter hS hw 1).prodMk (tfh_slice_iter hS hw 2))
  have hR := tfh_slice_iter hS hw 3
  have hat : ∀ p ∈ S, potH d (fun z => w (p.1, z)) p.2 =
      PotH d (jet2 (fun z => w (p.1, z)) p.2) (iteratedFDeriv ℝ 3 (fun z => w (p.1, z)) p.2) := by
    intro p hp
    obtain ⟨Ω, hLag, hΩO, hpΩ⟩ := hL p hp
    exact potH_eq_PotH hd hLag hΩO hpΩ
  intro p hp
  obtain ⟨Ω, hLag, hΩO, hpΩ⟩ := hL p hp
  have hinj : Function.Injective (fun v => (jet2 (fun z => w (p.1, z)) p.2).2.1 ![v]) := by
    intro v v' h
    apply hLag.inj p.2 hpΩ
    simpa [jet2] using h
  have hPot := contDiffAt_PotH (p := jet2 (fun z => w (p.1, z)) p.2) hd (hΩO p.2 hpΩ) hinj
    (iteratedFDeriv ℝ 3 (fun z => w (p.1, z)) p.2)
  have hc := hPot.comp_contDiffWithinAt p ((hJ p hp).prodMk (hR p hp))
  exact hc.congr (fun q hq => hat q hq) (hat p hp)

/-! ### The time derivative of the graph function -/

theorem tfh_dt_phi {I : Set ℝ} (hI : IsOpen I) {r : ℝ} {φ₀ : ℝ × 𝔼 → ℝ} {P : ℝ → 𝔼 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ₀ (I ×ˢ ball (0 : 𝔼) r))
    (hP : ∀ t ∈ I, ContDiffOn ℝ ∞ (P t) (ball (0 : 𝔼) r))
    (hstep : ∀ t ∈ I, ∀ z ∈ ball (0 : 𝔼) r, ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ φ₀) (t, z) (1, 0) (0, eb i) = fderiv ℝ (P t) z (eb i))
    (h0 : ∀ t ∈ I, φ₀ (t, 0) = 0) (hr : 0 < r) :
    ∀ t ∈ I, ∀ x ∈ ball (0 : 𝔼) r,
      HasDerivAt (fun s => φ₀ (s, x)) (P t x - P t 0) t := by
  classical
  intro t ht x hx
  have hSo : IsOpen (I ×ˢ ball (0 : 𝔼) r) := hI.prod isOpen_ball
  have hSn : ∀ z ∈ ball (0 : 𝔼) r, I ×ˢ ball (0 : 𝔼) r ∈ 𝓝 (t, z) := fun z hz =>
    hSo.mem_nhds ⟨ht, hz⟩
  have hH : ContDiffOn ℝ ∞ (fderiv ℝ φ₀) (I ×ˢ ball (0 : 𝔼) r) :=
    hφ.fderiv_of_isOpen hSo (by simp)
  have hHd : ∀ z ∈ ball (0 : 𝔼) r, DifferentiableAt ℝ (fderiv ℝ φ₀) (t, z) := fun z hz =>
    ((hH.contDiffAt (hSn z hz)).differentiableAt (by simp))
  have hφd : ∀ z ∈ ball (0 : 𝔼) r, DifferentiableAt ℝ φ₀ (t, z) := fun z hz =>
    ((hφ.contDiffAt (hSn z hz)).differentiableAt (by simp))
  have hq : ∀ z ∈ ball (0 : 𝔼) r,
      HasDerivAt (fun s => φ₀ (s, z)) (fderiv ℝ φ₀ (t, z) (1, 0)) t := fun z hz =>
    tf_hasDerivAt_slice_t (hφd z hz).hasFDerivAt
  have hq0 : fderiv ℝ φ₀ (t, 0) (1, 0) = 0 := by
    have h := hq 0 (mem_ball_self hr)
    have h' : HasDerivAt (fun s => φ₀ (s, 0)) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [hI.mem_nhds ht] with s hs using h0 s hs)
    exact h.unique h'
  have hslice : ContDiffOn ℝ ∞ (fun z => (t, z)) (ball (0 : 𝔼) r) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hmaps : MapsTo (fun z : 𝔼 => (t, z)) (ball (0 : 𝔼) r) (I ×ˢ ball (0 : 𝔼) r) :=
    fun z hz => ⟨ht, hz⟩
  have hqt : ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ₀ (t, z) (1, 0)) (ball (0 : 𝔼) r) :=
    (hH.comp hslice hmaps).clm_apply contDiffOn_const
  have hpt : ContDiffOn ℝ ∞ (P t) (ball (0 : 𝔼) r) := hP t ht
  have hder : ∀ z ∈ ball (0 : 𝔼) r,
      fderiv ℝ (fun z => fderiv ℝ φ₀ (t, z) (1, 0)) z = fderiv ℝ (P t) z := by
    intro z hz
    refine tf_ext_eb fun i => ?_
    have hd1 : HasFDerivAt (fun z => fderiv ℝ φ₀ (t, z) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : 𝔼))).comp
          ((fderiv ℝ (fderiv ℝ φ₀) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼))) z :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : 𝔼))).hasFDerivAt.comp z
        ((hHd z hz).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z))
    rw [hd1.fderiv, ← hstep t ht z hz i]
    have hsymm : IsSymmSndFDerivAt ℝ φ₀ (t, z) :=
      (hφ.contDiffAt (hSn z hz)).isSymmSndFDerivAt (n := ∞)
        (by simp; exact WithTop.coe_le_coe.2 le_top)
    have := hsymm (1, 0) (0, eb i)
    simpa using this.symm
  have hqd : DifferentiableOn ℝ (fun z => fderiv ℝ φ₀ (t, z) (1, 0)) (ball (0 : 𝔼) r) :=
    hqt.differentiableOn (by simp)
  have hpd : DifferentiableOn ℝ (fun z => P t z +
      (fderiv ℝ φ₀ (t, 0) (1, 0) - P t 0)) (ball (0 : 𝔼) r) :=
    (hpt.differentiableOn (by simp)).add_const _
  have heq := eqOn_ball_of_fderiv_eq (x₀ := (0 : 𝔼)) (R := r)
    (φ := fun z => fderiv ℝ φ₀ (t, z) (1, 0))
    (ψ := fun z => P t z + (fderiv ℝ φ₀ (t, 0) (1, 0) - P t 0))
    hqd hpd (fun z hz => by
      rw [fderiv_add_const]; exact hder z hz) (by simp)
  have h2 : fderiv ℝ φ₀ (t, x) (1, 0) = P t x +
      (fderiv ℝ φ₀ (t, 0) (1, 0) - P t 0) := heq hx
  have := hq x hx
  rw [h2, hq0] at this
  convert this using 1
  ring

/-! ### The key step -/

theorem tfh_step1 {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) (κ : ℝ) {y₀ : 𝕎}
    {a b R : ℝ} {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Ioo a b ×ˢ ball (0 : 𝔼) R))
    (hX : ∀ t ∈ Ioo a b, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) R))
    (hYO : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) R, Y (t, y) ∈ O)
    (hvel : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) R,
      HasDerivAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (t, y')) y) t)
    {I : Set ℝ} (hI : IsOpen I) (hIab : I ⊆ Ioo a b) {r : ℝ}
    {ξ : ℝ × 𝔼 → 𝔼} {φ₀ : ℝ × 𝔼 → ℝ}
    (hξ : ContDiffOn ℝ ∞ ξ (I ×ˢ ball (0 : 𝔼) r))
    (hξR : ∀ t ∈ I, ∀ x ∈ ball (0 : 𝔼) r, ξ (t, x) ∈ ball (0 : 𝔼) R)
    (hφ : ContDiffOn ℝ ∞ φ₀ (I ×ˢ ball (0 : 𝔼) r))
    (hgr : ∀ t ∈ I, ∀ x ∈ ball (0 : 𝔼) r,
      Y (t, ξ (t, x)) = graphX J0 U0 y₀ (fun x' => φ₀ (t, x')) x)
    {t : ℝ} (ht : t ∈ I) {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) r) (i : Fin n) :
    fderiv ℝ (fderiv ℝ φ₀) (t, x) (1, 0) (0, eb i) =
      fderiv ℝ (fun z => κ * potH d (fun y => Y (t, y)) (ξ (t, z))) x (eb i) := by
  classical
  have hSo : IsOpen (I ×ˢ ball (0 : 𝔼) r) := hI.prod isOpen_ball
  have hSn : I ×ˢ ball (0 : 𝔼) r ∈ 𝓝 (t, x) := hSo.mem_nhds ⟨ht, hx⟩
  have hyR : ξ (t, x) ∈ ball (0 : 𝔼) R := hξR t ht x hx
  have htab : t ∈ Ioo a b := hIab ht
  have hO : IsOpen (Ioo a b ×ˢ ball (0 : 𝔼) R) := isOpen_Ioo.prod isOpen_ball
  have hmem : (t, ξ (t, x)) ∈ Ioo a b ×ˢ ball (0 : 𝔼) R := ⟨htab, hyR⟩
  have hξd : DifferentiableAt ℝ ξ (t, x) := (hξ.contDiffAt hSn).differentiableAt (by simp)
  have hYd : DifferentiableAt ℝ Y (t, ξ (t, x)) :=
    (hY.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hφC : ContDiffOn ℝ ∞ (fderiv ℝ φ₀) (I ×ˢ ball (0 : 𝔼) r) :=
    hφ.fderiv_of_isOpen hSo (by simp)
  have hHd : DifferentiableAt ℝ (fderiv ℝ φ₀) (t, x) :=
    (hφC.contDiffAt hSn).differentiableAt (by simp)
  let Λ : (ℝ × 𝔼 →L[ℝ] ℝ) →L[ℝ] 𝔼 :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun c => ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), eb c))
  have hΛ : ∀ h c, Λ h c = h (0, eb c) := fun h c => rfl
  let w : ℝ × 𝔼 → 𝔼 := fun q => Λ (fderiv ℝ φ₀ q)
  have hwgrad : ∀ q ∈ I ×ˢ ball (0 : 𝔼) r, gradE (fun x' => φ₀ (q.1, x')) q.2 = w q := by
    intro q hq
    have hd' : DifferentiableAt ℝ φ₀ q :=
      (hφ.contDiffAt (hSo.mem_nhds hq)).differentiableAt (by simp)
    have e := tf_sd_eq hd'
    ext c
    have := congrArg (fun L => L (eb c)) e
    simpa [tf_sd, gradE, hΛ, w] using this
  have hG : ∀ q ∈ I ×ˢ ball (0 : 𝔼) r,
      Y (q.1, ξ q) = y₀ + U0 q.2 + J0 (U0 (w q)) := by
    intro q hq
    have := hgr q.1 hq.1 q.2 hq.2
    rw [show ξ q = ξ (q.1, q.2) from rfl, this]
    simp [graphX, hwgrad q hq]
  have hP : HasFDerivAt (fun q : ℝ × 𝔼 => ((q.1, ξ q) : ℝ × 𝔼))
      ((ContinuousLinearMap.fst ℝ ℝ 𝔼).prod (fderiv ℝ ξ (t, x))) (t, x) :=
    (hasFDerivAt_fst).prodMk hξd.hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × 𝔼 => Y (q.1, ξ q))
      ((fderiv ℝ Y (t, ξ (t, x))).comp
        ((ContinuousLinearMap.fst ℝ ℝ 𝔼).prod (fderiv ℝ ξ (t, x)))) (t, x) :=
    hYd.hasFDerivAt.comp (t, x) hP
  have hwd : HasFDerivAt w (Λ.comp (fderiv ℝ (fderiv ℝ φ₀) (t, x))) (t, x) :=
    Λ.hasFDerivAt.comp (t, x) hHd.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × 𝔼 => y₀ + U0 q.2 + J0 (U0 (w q)))
      ((U0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ 𝔼)) +
        ((J0.comp U0.toContinuousLinearMap).comp
          (Λ.comp (fderiv ℝ (fderiv ℝ φ₀) (t, x))))) (t, x) :=
    ((U0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ 𝔼)).hasFDerivAt.const_add y₀).add
      ((J0.comp U0.toContinuousLinearMap).hasFDerivAt.comp (t, x) hwd)
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun q : ℝ × 𝔼 => Y (q.1, ξ q))
    (by filter_upwards [hSn] with q hq using hG q hq)
  have hD := h1.unique h3
  have hv : ∀ v : ℝ × 𝔼, fderiv ℝ Y (t, ξ (t, x)) (v.1, fderiv ℝ ξ (t, x) v) =
      U0 v.2 + J0 (U0 (Λ (fderiv ℝ (fderiv ℝ φ₀) (t, x) v))) := by
    intro v
    have := congrArg (fun L => L v) hD
    simpa using this
  have hDy : ∀ z : 𝔼, fderiv ℝ Y (t, ξ (t, x)) (0, z) =
      fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) z := by
    intro z
    have := congrArg (fun L => L z) (tf_sd_eq hYd)
    simpa [tf_sd] using this.symm
  have hvY : fderiv ℝ Y (t, ξ (t, x)) (1, 0) = κ • velH d (fun y' => Y (t, y')) (ξ (t, x)) :=
    (tf_hasDerivAt_slice_t hYd.hasFDerivAt).unique (hvel t htab _ hyR)
  have hE1 : J0 (U0 (Λ (fderiv ℝ (fderiv ℝ φ₀) (t, x) (1, 0)))) =
      κ • velH d (fun y' => Y (t, y')) (ξ (t, x)) +
        fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (1, 0)) := by
    have := hv (1, 0)
    simp only [map_zero, zero_add] at this
    have e : ((1 : ℝ), fderiv ℝ ξ (t, x) (1, 0)) = ((1 : ℝ), (0 : 𝔼)) + (0, fderiv ℝ ξ (t, x) (1, 0)) := by
      simp
    rw [e, map_add, hvY, hDy] at this
    exact this.symm
  have hE2 : ∀ i : Fin n, fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (0, eb i)) =
      U0 (eb i) + J0 (U0 (Λ (fderiv ℝ (fderiv ℝ φ₀) (t, x) (0, eb i)))) := by
    intro i
    have := hv (0, eb i)
    rw [← hDy]
    exact this
  have hpd : DifferentiableAt ℝ (potH d (fun y => Y (t, y))) (ξ (t, x)) :=
    iv_potH_diff hd.toIsAK (hX t htab) (hYO t htab) hyR
  have hξtd : DifferentiableAt ℝ (fun z => ξ (t, z)) x :=
    ((tg_slice hξ ht).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hξi : fderiv ℝ (fun z => ξ (t, z)) x (eb i) = fderiv ℝ ξ (t, x) (0, eb i) := by
    have := congrArg (fun L => L (eb i)) (tf_sd_eq hξd)
    simpa [tf_sd] using this
  have hL : ⟪J0 (J0 (U0 (Λ (fderiv ℝ (fderiv ℝ φ₀) (t, x) (1, 0))))),
      fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (0, eb i))⟫ =
      -(Λ (fderiv ℝ (fderiv ℝ φ₀) (t, x) (1, 0)) i) := by
    rw [J0_J0, inner_neg_left, hE2 i, inner_add_right, gb_UU, gb_UJU isLagFrame_U0]
    simp [eb, EuclideanSpace.inner_single_right]
  have hR : ⟪J0 (κ • velH d (fun y' => Y (t, y')) (ξ (t, x)) +
        fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (1, 0))),
      fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (0, eb i))⟫ =
      - (κ * fderiv ℝ (potH d (fun y => Y (t, y))) (ξ (t, x)) (fderiv ℝ ξ (t, x) (0, eb i))) := by
    rw [map_add, inner_add_left,
      lag_J0_of_isLagH hd (hX t htab) (hYO t htab) hyR, add_zero, map_smul, inner_smul_left,
      J0_skew, real_inner_comm,
      tfh_Jinner_velH hd (hX t htab) (hYO t htab) hyR]
    simp
  have h6 : ⟪J0 (J0 (U0 (Λ (fderiv ℝ (fderiv ℝ φ₀) (t, x) (1, 0))))),
      fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (0, eb i))⟫ =
      ⟪J0 (κ • velH d (fun y' => Y (t, y')) (ξ (t, x)) +
        fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (1, 0))),
      fderiv ℝ (fun y' => Y (t, y')) (ξ (t, x)) (fderiv ℝ ξ (t, x) (0, eb i))⟫ := by
    rw [hE1]
  rw [hL, hR, neg_inj, ← hξi] at h6
  have hc : fderiv ℝ (fun z => κ * potH d (fun y => Y (t, y)) (ξ (t, z))) x (eb i) =
      κ * fderiv ℝ (potH d (fun y => Y (t, y))) (ξ (t, x)) (fderiv ℝ (fun z => ξ (t, z)) x (eb i)) := by
    have hcomp0 := hpd.hasFDerivAt.comp x hξtd.hasFDerivAt
    have hcomp : HasFDerivAt (fun z => potH d (fun y => Y (t, y)) (ξ (t, z)))
        ((fderiv ℝ (potH d (fun y => Y (t, y))) (ξ (t, x))).comp (fderiv ℝ (fun z => ξ (t, z)) x)) x :=
      hcomp0
    rw [(hcomp.const_mul κ).fderiv]
    rfl
  rw [hc, ← h6]
  rfl

/-! ### The theorem -/

theorem exists_time_graph_flowH [FiniteDimensional ℝ 𝕎] {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎}
    (hd : IsDarboux d O) (κ : ℝ) (y₀ : 𝕎)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {R : ℝ} {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Ioo a b ×ˢ ball (0 : 𝔼) R))
    (hX : ∀ t ∈ Ioo a b, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) R))
    (hYO : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) R, Y (t, y) ∈ O)
    (hvel : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) R,
      HasDerivAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (t, y')) y) t)
    (hgraph : ∀ y ∈ ball (0 : 𝔼) R, horC U0 y₀ (Y (t₀, y)) = y)
    {r R' : ℝ} (hr : 0 < r) (hrR' : r < R') (hR'R : R' < R) :
    ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo a b ∧
      ∃ (ξ : ℝ × 𝔼 → 𝔼) (φ : ℝ × 𝔼 → ℝ),
        ContDiffOn ℝ ∞ ξ (Ioo (t₀ - δ) (t₀ + δ) ×ˢ ball (0 : 𝔼) r) ∧
        ContDiffOn ℝ ∞ φ (Ioo (t₀ - δ) (t₀ + δ) ×ˢ ball (0 : 𝔼) r) ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          InjOn (fun y => horC U0 y₀ (Y (t, y))) (ball (0 : 𝔼) R') ∧
          (∀ y ∈ ball (0 : 𝔼) R',
            Function.Injective (fderiv ℝ (fun y' => horC U0 y₀ (Y (t, y'))) y) ∧
            ‖fderiv ℝ (fun y' => horC U0 y₀ (Y (t, y'))) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 4) ∧
          (∀ x ∈ ball (0 : 𝔼) r,
            ξ (t, x) ∈ ball (0 : 𝔼) R' ∧ horC U0 y₀ (Y (t, ξ (t, x))) = x ∧
            Y (t, ξ (t, x)) = y₀ + graphH (fun x' => φ (t, x')) x ∧
            HasDerivAt (fun s => φ (s, x)) (κ * potH d (fun y => Y (t, y)) (ξ (t, x))) t) ∧
          (∀ y ∈ ball (0 : 𝔼) R',
            horC U0 y₀ (Y (t, y)) ∈ ball (0 : 𝔼) r → ξ (t, horC U0 y₀ (Y (t, y))) = y) := by
  classical
  have hlag : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) R, ∀ u w,
      ⟪J0 (fderiv ℝ (fun y' => Y (t, y')) y u), fderiv ℝ (fun y' => Y (t, y')) y w⟫ = 0 :=
    fun t ht y hy u w => lag_J0_of_isLagH hd (hX t ht) (hYO t ht) hy u w
  obtain ⟨δ, hδ, hsub, ξ, φ₀, hξ, hφ, hper⟩ := exists_time_graph (J := J0) J0_inner J0_J0
    isLagFrame_U0 finrank_W y₀ ht₀ hY hlag hgraph hr hrR' hR'R
  have ht₀I : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hξR : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x ∈ ball (0 : 𝔼) r, ξ (t, x) ∈ ball (0 : 𝔼) R :=
    fun t ht x hx => ball_subset_ball hR'R.le ((hper t ht).2.2.1 x hx).1
  have hgr : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x ∈ ball (0 : 𝔼) r,
      Y (t, ξ (t, x)) = graphX J0 U0 y₀ (fun x' => φ₀ (t, x')) x :=
    fun t ht x hx => ((hper t ht).2.2.1 x hx).2.2
  have h0 : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), φ₀ (t, 0) = 0 := fun t ht => (hper t ht).2.2.2.2
  have hO : IsOpen (Ioo a b ×ˢ ball (0 : 𝔼) R) := isOpen_Ioo.prod isOpen_ball
  have hPf := tfh_contDiffOn_potH_family hd.toIsAK hO hY
    (fun p hp => ⟨ball (0 : 𝔼) R, hX p.1 hp.1, hYO p.1 hp.1, hp.2⟩)
  have hPt : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ContDiffOn ℝ ∞
      (fun z => κ * potH d (fun y => Y (t, y)) (ξ (t, z))) (ball (0 : 𝔼) r) := by
    intro t ht
    have h1 : ContDiffOn ℝ ∞ (fun x => potH d (fun y => Y (t, y)) x) (ball (0 : 𝔼) R) :=
      tg_slice hPf (hsub ht)
    exact contDiffOn_const.mul (h1.comp (tg_slice hξ ht) fun z hz => hξR t ht z hz)
  have hdt := tfh_dt_phi (isOpen_Ioo (a := t₀ - δ) (b := t₀ + δ)) hφ hPt
    (fun t ht z hz i => tfh_step1 hd κ hY hX hYO hvel isOpen_Ioo hsub hξ hξR hφ hgr ht hz i) h0 hr
  have hp0 : ContDiffOn ℝ ∞ (fun s => κ * potH d (fun y => Y (s, y)) (ξ (s, 0)))
      (Ioo (t₀ - δ) (t₀ + δ)) := by
    have h1a : ContDiffOn ℝ ∞ (fun s : ℝ => ((s, (0 : 𝔼)) : ℝ × 𝔼)) (Ioo (t₀ - δ) (t₀ + δ)) :=
      contDiffOn_id.prodMk (contDiffOn_const (c := (0 : 𝔼)))
    have h1b : ContDiffOn ℝ ∞ (fun s : ℝ => ξ (s, 0)) (Ioo (t₀ - δ) (t₀ + δ)) :=
      hξ.comp h1a (fun s hs => ⟨hs, mem_ball_self hr⟩)
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => ((s, ξ (s, 0)) : ℝ × 𝔼)) (Ioo (t₀ - δ) (t₀ + δ)) :=
      contDiffOn_id.prodMk h1b
    have hmaps : MapsTo (fun s : ℝ => ((s, ξ (s, 0)) : ℝ × 𝔼))
        (Ioo (t₀ - δ) (t₀ + δ)) (Ioo a b ×ˢ ball (0 : 𝔼) R) :=
      fun s hs => ⟨hsub hs, hξR s hs 0 (mem_ball_self hr)⟩
    have hc := hPf.comp h1 hmaps
    have hc' : ContDiffOn ℝ ∞ (fun s => potH d (fun y => Y (s, y)) (ξ (s, 0)))
        (Ioo (t₀ - δ) (t₀ + δ)) := hc.congr fun s hs => by simp only [Function.comp_apply]
    exact contDiffOn_const.mul hc'
  obtain ⟨hcd, hcC⟩ := tf_primitive ht₀I hp0
  refine ⟨δ, hδ, hsub, ξ, fun q => φ₀ q +
    ∫ s in t₀..q.1, κ * potH d (fun y => Y (s, y)) (ξ (s, 0)), hξ, ?_, ?_⟩
  · exact hφ.add (hcC.comp contDiffOn_fst (fun q hq => hq.1))
  intro t ht
  obtain ⟨hinj', hder, hpos, hleft, -⟩ := hper t ht
  refine ⟨hinj', hder, fun x hx => ⟨(hpos x hx).1, (hpos x hx).2.1, ?_, ?_⟩, hleft⟩
  · rw [(hpos x hx).2.2, graphX_J0_U0]
    simp only [graphH, fderiv_add_const]
  · have h1 := hdt t ht x hx
    have h2 := h1.add (hcd t ht)
    exact h2.congr_deriv (by ring)

/-- info: 'CWFlow.AK.exists_time_graph_flowH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_time_graph_flowH

end CWFlow.AK
