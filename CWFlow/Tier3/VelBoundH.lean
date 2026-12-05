import CWFlow.Tier3.GaugeTermH
import CWFlow.AK.NormalFlowAKAlg
import CWFlow.Extension.VelBound

/-!
# A bound for the velocity of a graph and its reparametrizations, in Darboux data (tier 3, P14j)

Chart-level part of `Extension/VelBound.lean` for variable `h`.

* `vbVH d p`: the velocity of the graph `graphH ψ` as a function of the jet `p = jp N ψ x` (all `2n` components;
  its `inl` components are `vSymH`), `velH_graphH : velH d (graphH ψ) x = vbVH d (jp N ψ x)`.
* `vb_graph_boundH`: if the low jet stays in a compact `K ⊆ UH n O` and `jet m ψ x` is bounded by `R` for
  `m ≤ N + 1`, then `velH d (graphH ψ)` and its derivative at `x` are bounded by a constant depending only on
  `(d, K, R)`.
* `vb_reparamH`: a Lagrangian immersion `X` that is, near `y`, a graph `graphH ψ ∘ (horC U0 0 ∘ X)` has
  `velH d X = velH d (graphH ψ) ∘ τ` near `y` with `τ = horC U0 0 ∘ X`, and `‖Dτ v‖ ≤ ‖DX v‖`.

What remains (needs the global graph chart seam of P14g2/P14h): the manifold statement `exists_const_vel_bound`.
-/

open Set Metric MeasureTheory
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

namespace CWFlow.AK

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- The velocity of a graph as a function of the jets (all components). -/
noncomputable def vbVH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : 𝕎 :=
  WithLp.toLp 2 fun i => ∑ k, ∑ a, ∑ b, d.J (wPt (lowH p)) i k * dXq (lowH p) a k *
    ginvSymH d p ![a, b] * totalD (potSymH d (N := N)) p (EuclideanSpace.single b 1)

theorem vbVH_inl (d : AKData (Fin n ⊕ Fin n)) (p : P n N) (c : Fin n) :
    vbVH d p (Sum.inl c) = vSymH d p c := rfl

section sym

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {A : Set (P n N)}

theorem isSymbol_vbVH_comp (hd : IsAK d O) (h : AdmH O A) (hN : 5 ≤ N) (i : Fin n ⊕ Fin n) :
    IsSymbol A 2 2 (fun p : P n N => vbVH d p i) := by
  have hG := isSymbol_ginvSymH hd h
  have hg : ∀ a b : Fin n, IsSymbol A 0 0 (fun p : P n N => ginvSymH d p ![a, b]) :=
    fun a b => hG.clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 → Fin n => ℝ) ![a, b])
  have hP := (isSymbol_potSymH hd h (by omega : 4 ≤ N)).totalD (by omega) h.hlow
  have hP' : ∀ b : Fin n, IsSymbol A 2 2
      (fun p : P n N => totalD (potSymH d (N := N)) p (EuclideanSpace.single b 1)) := fun b =>
    (hP.clm_comp (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (Fin n)))).mono (by omega) (by omega)
  have hJ : ∀ k : Fin n ⊕ Fin n, IsSymbol A 0 0
      (fun p : P n N => d.J (wPt (lowH p)) i k) := fun k =>
    h.symbol hd.isOpen (c := fun q : QH n => d.J (wPt q) i k)
      ((hd.smooth_J _ _).comp contDiff_wPt.contDiffOn (fun q hq => hq))
  have hX : ∀ (a : Fin n) (k : Fin n ⊕ Fin n), IsSymbol A 0 0
      (fun p : P n N => dXq (lowH p) a k) := fun a k =>
    h.symbol hd.isOpen (c := fun q : QH n => dXq q a k) (cd_dXq a k).contDiffOn
  have hterm : ∀ k a b, IsSymbol A 2 2 (fun p : P n N =>
      d.J (wPt (lowH p)) i k * dXq (lowH p) a k * ginvSymH d p ![a, b] *
        totalD (potSymH d (N := N)) p (EuclideanSpace.single b 1)) := fun k a b =>
    ((((hJ k).mul (hX a k)).mul (hg a b)).mul (hP' b)).mono (by omega) (by omega)
  have hs : IsSymbol A 2 2 (fun p : P n N => ∑ k, ∑ a, ∑ b,
      d.J (wPt (lowH p)) i k * dXq (lowH p) a k * ginvSymH d p ![a, b] *
        totalD (potSymH d (N := N)) p (EuclideanSpace.single b 1)) :=
    IsSymbol.sum h.isOpen _ fun k _ => IsSymbol.sum h.isOpen _ fun a _ =>
      IsSymbol.sum h.isOpen _ fun b _ => hterm k a b
  exact hs

theorem contDiffOn_vbVH (hd : IsAK d O) (h : AdmH O A) (hN : 5 ≤ N) :
    ContDiffOn ℝ ∞ (vbVH d : P n N → 𝕎) A :=
  (contDiffOn_piLp 2).2 fun i => (isSymbol_vbVH_comp hd h hN i).smooth

theorem velH_graphH (hd : IsDarboux d O) (h : AdmH O A) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hN : 5 ≤ N) {x : 𝔼} (hx : jp N φ x ∈ A) :
    velH d (graphH φ) x = vbVH d (jp N φ x) := by
  have hxO : graphH φ x ∈ O := by
    obtain ⟨K, hK, hKU, hAK⟩ := h.compact
    have : lowH (jp N φ x) ∈ UH n O := hKU (hAK ⟨_, hx, rfl⟩)
    rw [← wPt_lowH_jp (N := N) (by omega) φ x]
    exact this
  have hV := isOpen_graphH_preimage hd.isOpen hφ
  have hev : potH d (graphH φ) =ᶠ[nhds x] fun y => potSymH d (jp N φ y) := by
    filter_upwards [hV.mem_nhds hxO] with y hy
    exact potH_graphH_eq_potSymH hd hφ (by omega) hy
  have hderiv : HasFDerivAt (fun y => potSymH d (jp N φ y))
      (totalD (potSymH d (N := N)) (jp N φ x)) x :=
    hasFDerivAt_symbol_jp (isSymbol_potSymH hd.toIsAK h (by omega : 4 ≤ N)) (by omega) hφ hx
  have hb : ∀ b : Fin n, fderiv ℝ (potH d (graphH φ)) x (ebn b) =
      totalD (potSymH d (N := N)) (jp N φ x) (EuclideanSpace.single b 1) := by
    intro b
    rw [hev.fderiv_eq, hderiv.fderiv]
  have hg : ∀ a b : Fin n, (gH d (graphH φ) x)⁻¹ a b = ginvSymH d (jp N φ x) ![a, b] := by
    intro a b
    simp only [ginvSymH_apply, gH_graphH (by omega : 3 ≤ N) hφ]
  unfold vbVH velH
  congr 1
  funext i
  simp only [hb, hg, dXq_lowH_jp (by omega : 3 ≤ N) hφ x, ← wPt_lowH_jp (by omega : 3 ≤ N) φ x]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

end sym

/-! ### The velocity of a graph with bounded jets -/

theorem vb_graph_boundH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) (hN : 5 ≤ N)
    {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ψ : 𝔼 → ℝ}, ContDiff ℝ ∞ ψ → ∀ {x : 𝔼},
      lowH (jp N ψ x) ∈ K → ‖x‖ ≤ R → (∀ m ≤ N + 1, ‖jet m ψ x‖ ≤ R) →
      ‖velH d (graphH ψ) x‖ ≤ C ∧ DifferentiableAt ℝ (velH d (graphH ψ)) x ∧
        ∀ w, ‖fderiv ℝ (velH d (graphH ψ)) x w‖ ≤ C * ‖w‖ := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open (isOpen_UH hd.isOpen) hKU
  set A : Set (P n N) := {p | ‖p‖ < |R| + 1} ∩ (lowH (n := n) (N := N)) ⁻¹' (Metric.thickening δ K)
    with hAdef
  have hAopen : IsOpen A :=
    (isOpen_lt continuous_norm continuous_const).inter
      (Metric.isOpen_thickening.preimage (lowH (n := n) (N := N)).continuous)
  have hAd : AdmH O A := by
    refine ⟨hAopen, ⟨Metric.cthickening δ K, hK.cthickening, hthick, ?_⟩, ⟨|R| + 1, ?_⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact Metric.thickening_subset_cthickening δ K hp.2
    · intro p hp
      exact ((norm_le_pi_norm p.2 0).trans (le_max_right _ _)).trans hp.1.le
  have hsm := contDiffOn_vbVH hd.toIsAK hAd hN
  set Cc : Set (P n N) := closedBall (0 : P n N) R ∩ (lowH (n := n) (N := N)) ⁻¹' K with hCc
  have hCcc : IsCompact Cc :=
    (isCompact_closedBall (0 : P n N) R).inter_right (hK.isClosed.preimage (lowH (n := n) (N := N)).continuous)
  have hCcA : Cc ⊆ A := by
    intro p hp
    have hpR : ‖p‖ ≤ R := by simpa using hp.1
    exact ⟨by have := le_abs_self R; simp only [mem_setOf_eq]; linarith,
      Metric.self_subset_thickening hδ K hp.2⟩
  obtain ⟨C1, hC1⟩ := hCcc.exists_bound_of_continuousOn (hsm.continuousOn.mono hCcA)
  obtain ⟨C3, hC3⟩ := hCcc.exists_bound_of_continuousOn
    ((hsm.continuousOn_fderiv_of_isOpen hAopen (by simp)).mono hCcA)
  obtain ⟨c, hc1, hjp⟩ := vb_fderiv_jp_le n N
  have a1 := le_abs_self C1
  have a3 := le_abs_self C3
  have b1 := abs_nonneg C1
  have b3 := abs_nonneg C3
  have hcR : 0 ≤ c * (1 + |R|) := by positivity
  refine ⟨(|C1| + |C3|) * (1 + c * (1 + |R|)), by positivity, ?_⟩
  intro ψ hψ x hxK hxR hjet
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hjet 0 (by omega))
  have hRabs : |R| = R := abs_of_nonneg hR0
  have hpR : ‖jp N ψ x‖ ≤ R := by
    rw [Prod.norm_def]
    refine max_le hxR ((pi_norm_le_iff_of_nonneg hR0).2 fun m => ?_)
    exact hjet m (by have := m.2; omega)
  have hpC : jp N ψ x ∈ Cc := ⟨by simpa using hpR, hxK⟩
  have hpA : jp N ψ x ∈ A := hCcA hpC
  have hVd : DifferentiableAt ℝ (vbVH d : P n N → 𝕎) (jp N ψ x) :=
    (hsm.contDiffAt (hAopen.mem_nhds hpA)).differentiableAt (by simp)
  have hev : velH d (graphH ψ) =ᶠ[𝓝 x] fun y => vbVH d (jp N ψ y) := by
    have hopen : IsOpen {y | jp N ψ y ∈ A} := hAopen.preimage (contDiff_jp hψ).continuous
    filter_upwards [hopen.mem_nhds hpA] with y hy
    exact velH_graphH hd hAd hψ hN hy
  have hvx : HasFDerivAt (velH d (graphH ψ)) _ x :=
    (hVd.hasFDerivAt.comp x (hasFDerivAt_jp (N := N) hψ x)).congr_of_eventuallyEq hev
  have hK1 : ‖vbVH d (jp N ψ x)‖ ≤ |C1| + |C3| := by
    have := hC1 _ hpC
    linarith
  refine ⟨?_, hvx.differentiableAt, fun w => ?_⟩
  · rw [velH_graphH hd hAd hψ hN hpA]
    calc _ ≤ |C1| + |C3| := hK1
      _ ≤ (|C1| + |C3|) * (1 + c * (1 + |R|)) := by nlinarith [mul_nonneg (add_nonneg b1 b3) hcR]
  · rw [hvx.fderiv, ContinuousLinearMap.comp_apply]
    rw [← (hasFDerivAt_jp (N := N) hψ x).fderiv]
    have hδb : ‖fderiv ℝ (jp N ψ) x w‖ ≤ c * (1 + R) * ‖w‖ := hjp hψ x R hR0 hjet w
    have h3 : ‖fderiv ℝ (vbVH d : P n N → 𝕎) (jp N ψ x)‖ ≤ |C1| + |C3| := by
      have := hC3 _ hpC
      linarith
    calc _ ≤ ‖fderiv ℝ (vbVH d : P n N → 𝕎) (jp N ψ x)‖ * ‖fderiv ℝ (jp N ψ) x w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (|C1| + |C3|) * (c * (1 + R) * ‖w‖) :=
          mul_le_mul h3 hδb (norm_nonneg _) (add_nonneg b1 b3)
      _ ≤ (|C1| + |C3|) * (1 + c * (1 + |R|)) * ‖w‖ := by
          rw [hRabs]
          have := norm_nonneg w
          have h0 : 0 ≤ |C1| + |C3| := add_nonneg b1 b3
          nlinarith [mul_nonneg h0 this, mul_nonneg (mul_nonneg h0 this) (by linarith : (0 : ℝ) ≤ c)]

/-! ### Reparametrization onto a graph -/

theorem graphX_J0_U0_zero (ψ : 𝔼 → ℝ) : graphX (J0 (n := n)) U0 0 ψ = graphH ψ := by
  funext x
  rw [graphX_J0_U0, zero_add]

theorem norm_le_fderiv_graphH {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x w : 𝔼) :
    ‖w‖ ≤ ‖fderiv ℝ (graphH ψ) x w‖ := by
  have := vb_norm_le_fderiv_graphX (isLagFrame_U0 (n := n)) (0 : 𝕎) hψ x w
  rwa [graphX_J0_U0_zero] at this

theorem vb_reparamH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O)
    {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {X : 𝔼 → 𝕎} {B : Set 𝔼} (hB : IsOpen B)
    (hX : ContDiffOn ℝ ∞ X B) (hinj : ∀ z ∈ B, Function.Injective (fderiv ℝ X z))
    (hXO : ∀ z ∈ B, X z ∈ O) {y : 𝔼} (hy : y ∈ B)
    (heq : ∀ᶠ z in 𝓝 y, X z = graphH ψ (horC U0 (0 : 𝕎) (X z))) :
    (velH d X =ᶠ[𝓝 y] fun z => velH d (graphH ψ) (horC U0 (0 : 𝕎) (X z))) ∧
    DifferentiableAt ℝ (fun z => horC U0 (0 : 𝕎) (X z)) y ∧
    (∀ v, ‖fderiv ℝ (fun z => horC U0 (0 : 𝕎) (X z)) y v‖ ≤ ‖fderiv ℝ X y v‖) ∧
    fderiv ℝ X y = (fderiv ℝ (graphH ψ) (horC U0 (0 : 𝕎) (X y))).comp
      (fderiv ℝ (fun z => horC U0 (0 : 𝕎) (X z)) y) := by
  set G := graphH ψ with hGdef
  set τ : 𝔼 → 𝔼 := fun z => horC U0 (0 : 𝕎) (X z) with hτdef
  have hG : ContDiff ℝ ∞ G := by
    rw [hGdef, ← graphX_J0_U0_zero]
    exact contDiff_graphX hψ
  have hhor : ContDiff ℝ ∞ (horC U0 (0 : 𝕎)) := by
    have : ContDiff ℝ ∞ (fun v : 𝕎 => horCL U0 (v - 0)) :=
      (horCL U0).contDiff.comp (contDiff_id.sub contDiff_const)
    exact this
  have hτ : ContDiffOn ℝ ∞ τ B := hhor.comp_contDiffOn hX
  have hτd : ∀ z ∈ B, DifferentiableAt ℝ τ z := fun z hz =>
    (hτ.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨t, ht, hto, hyt⟩ := _root_.eventually_nhds_iff.1 heq
  have hNo : IsOpen (t ∩ B) := hto.inter hB
  have hyN : y ∈ t ∩ B := ⟨hyt, hy⟩
  have hXτ : ∀ z ∈ t ∩ B, X =ᶠ[𝓝 z] G ∘ τ := fun z hz => by
    filter_upwards [hNo.mem_nhds hz] with w hw using ht w hw.1
  have hder : ∀ z ∈ t ∩ B, fderiv ℝ X z = (fderiv ℝ G (τ z)).comp (fderiv ℝ τ z) := fun z hz => by
    rw [(hXτ z hz).fderiv_eq]
    exact fderiv_comp z (hG.differentiable (by simp) (τ z)) (hτd z hz.2)
  have hGinj : ∀ x, Function.Injective (fderiv ℝ G x) := by
    intro x u v huv
    have h1 := norm_le_fderiv_graphH hψ x (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have hinjτ : ∀ z ∈ t ∩ B, Function.Injective (fderiv ℝ τ z) := fun z hz => by
    have h1 := hinj z hz.2
    rw [hder z hz] at h1
    exact Function.Injective.of_comp (f := ⇑(fderiv ℝ G (τ z))) h1
  have hdet : ∀ z ∈ t ∩ B, (fderiv ℝ τ z).det ≠ 0 := fun z hz => by
    rw [ContinuousLinearMap.det]
    have h := LinearEquiv.isUnit_det'
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ τ z : 𝔼 →ₗ[ℝ] 𝔼) (hinjτ z hz))
    have e : ((LinearEquiv.ofInjectiveEndo (fderiv ℝ τ z : 𝔼 →ₗ[ℝ] 𝔼) (hinjτ z hz) : 𝔼 ≃ₗ[ℝ] 𝔼) :
        𝔼 →ₗ[ℝ] 𝔼) = (fderiv ℝ τ z : 𝔼 →ₗ[ℝ] 𝔼) :=
      LinearMap.ext fun v => by
        rw [LinearEquiv.coe_coe, LinearEquiv.coe_ofInjectiveEndo]
    rw [e] at h
    exact h.ne_zero
  have hV := isOpen_graphH_preimage hd.isOpen hψ
  have hL : IsLagH d G {y | G y ∈ O} := isLagH_graphH hd hV hψ.contDiffOn (fun y hy => hy)
  have hvel : ∀ z ∈ t ∩ B, velH d X z = velH d G (τ z) := fun z hz => by
    rw [velH_congr (hXτ z hz)]
    refine velH_comp hd.toIsAK hL (fun y hy => hy) hNo (hτ.mono inter_subset_right) ?_ hdet hz
    intro w hw
    show G (τ w) ∈ O
    rw [← ht w hw.1]
    exact hXO w hw.2
  refine ⟨?_, hτd y hy, fun v => ?_, hder y hyN⟩
  · filter_upwards [hNo.mem_nhds hyN] with z hz using hvel z hz
  · rw [hder y hyN, ContinuousLinearMap.comp_apply]
    exact norm_le_fderiv_graphH hψ _ _

/-- info: 'CWFlow.AK.velH_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms velH_graphH

/-- info: 'CWFlow.AK.vb_graph_boundH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vb_graph_boundH

/-- info: 'CWFlow.AK.vb_reparamH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vb_reparamH

end CWFlow.AK
