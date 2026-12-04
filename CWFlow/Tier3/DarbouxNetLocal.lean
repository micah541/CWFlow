import CWFlow.Tier3.ScaledChart

/-!
# Chart-level ingredients of the Darboux net (tier 3, blueprint P13d)

* `exists_scaledChartsFrame`: the frame version of `exists_scaledCharts`: for every adapted frame `π` over `K₀`
  (`FrameSet`) and `r ≤ r₀` there is a scaled Darboux chart `Υ` with `Υ 0 = π.1` and `DΥ(0) = r • π.2 ∘ T0`.
* `bijective_fderiv_of_darboux`: a map whose rescaled pull-back data are Darboux has invertible derivative.
* `local_cover`: one chart `Υ` (with `DΥ(0) = r • B π ∘ T0` invertible) serves, with small `z` and small slope, all
  frames `π'` near `π`.  Slope of `(DΥ z)⁻¹ L'` over the horizontal subspace, where `L' = B π' (· , 0)`, is measured
  through `T0`: `‖(T0 u).2‖ < δ ‖(T0 u).1‖`.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Local

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

set_option maxHeartbeats 4000000 in
/-- **Scaled Darboux charts centred at an adapted frame** (frame version of `exists_scaledCharts`). -/
theorem exists_scaledChartsFrame {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) (hdim : Fintype.card ι = n + n)
    {K₀ : Set 𝕍} (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) :
    ∃ r₀ > 0, ∃ c > 0, ∀ π ∈ FrameSet n d K₀, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ Υ : 𝕎 → 𝕍, Υ 0 = π.1 ∧ (∀ u : 𝕎, fderiv ℝ Υ 0 u = r • π.2 (T0 u)) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, Υ w ∈ O) ∧ Set.InjOn Υ (Metric.ball (0 : 𝕎) 10) ∧
        ContDiffOn ℝ ∞ Υ (Metric.ball (0 : 𝕎) 10) ∧
        IsDarboux (scaledPull d r Υ) (Metric.ball (0 : 𝕎) 10) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
          |(scaledPull d r Υ).h w k l - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) k l| ≤ c * r) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
          ‖fderiv ℝ (fun w' => (scaledPull d r Υ).h w' k l) w‖ ≤ c * r) := by
  classical
  have hPi : IsCompact (FrameSet n d K₀) := isCompact_frameSet hd hK₀ hK₀O
  obtain ⟨ρ, hρ, U, hUo, hKU, F, hFs, hF0, hFO, hFpb⟩ :=
    exists_darbouxFamily hd hPi (fun π hπ => hK₀O hπ.1) (fun π hπ => hπ.2.1)
  obtain ⟨Lam, hLam, hLamb⟩ := exists_h_upper hd hK₀ hK₀O
  have hcpos : 0 < (Real.sqrt Lam)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hLam)
  obtain ⟨r₀, hr₀, c, hc, Λ, haux⟩ := scaledCharts_aux (P := 𝒫) hd hdim hPi hUo hρ F hFs
    (fun π hπ q hq => hKU (mk_mem_prod hπ hq)) hFO hFpb hcpos
    (fun π hπ u => by rw [(hF0 π hπ).2]; exact frame_lower hLam hLamb hπ u)
    (fun π hπ k l => by
      rw [(hF0 π hπ).2, (hF0 π hπ).1]
      rw [frame_orth_T0 hπ]
      simp [ebW_apply, Matrix.one_apply, eq_comm])
  refine ⟨r₀, hr₀, c, hc, ?_⟩
  intro π hπ r hr hrr
  obtain ⟨hder, hO, hinj, hsm, hdar, h1, h2, -⟩ := haux π hπ r hr hrr
  refine ⟨fun w : 𝕎 => F π (T0 (r • w)), ?_, ?_, hO, hinj, hsm, hdar, h1, h2⟩
  · show F π (T0 (r • (0 : 𝕎))) = π.1
    rw [smul_zero, map_zero]
    exact (hF0 _ hπ).1
  · intro u
    rw [hder u, (hF0 _ hπ).2]

/-- A map whose rescaled pull-back data are Darboux on `S` has bijective derivative on `S`. -/
theorem bijective_fderiv_of_darboux {d : AKData ι} {r : ℝ} {Υ : 𝕎 → 𝕍} {S : Set 𝕎}
    (hdim : Fintype.card ι = n + n) (hdar : IsDarboux (scaledPull d r Υ) S) {w : 𝕎} (hw : w ∈ S) :
    Function.Bijective (fderiv ℝ Υ w) := by
  have hinj : Function.Injective (fderiv ℝ Υ w) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    have hpos := bilW_pos (hdar.h_pos w hw) hne
    have h2 : bilW ((scaledPull d r Υ).h w) u u =
        bilW ((scaleAK ((r ^ 2)⁻¹) d).h (Υ w)) (fderiv ℝ Υ w u) (fderiv ℝ Υ w u) :=
      bilW_conj _ _ _ _ _ _ (jacW_mulVec w u) (jacW_mulVec w u)
    rw [h2, hu] at hpos
    simp [bilW] at hpos
  have hfin : Module.finrank ℝ 𝕎 = Module.finrank ℝ 𝕍 := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, hdim]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ Υ w).toLinearMap)).1 hinj⟩

/-- Real-number core of the slope estimate. -/
theorem slope_est_aux {C η β θ ε₀ X D Nu N0 : ℝ} (hC : 0 < C) (hη0 : 0 ≤ η) (hη1 : C * η ≤ 1 / 2)
    (hη2 : 4 * C ^ 2 * (β + 1) * η ≤ ε₀) (hθ : 4 * C * θ ≤ ε₀) (hβ : 0 ≤ β) (hX : 0 ≤ X) (hD0 : 0 ≤ D)
    (hDb : D ≤ C * (η * Nu + θ * X)) (hNu : Nu ≤ N0 + D) (hN0 : N0 ≤ C * (β * X)) : D ≤ ε₀ * X := by
  have h1 : C * η * Nu ≤ C * η * (C * (β * X) + D) :=
    mul_le_mul_of_nonneg_left (hNu.trans (add_le_add_left hN0 D)) (mul_nonneg hC.le hη0)
  have h2 : D * (C * η) ≤ D * (1 / 2) := mul_le_mul_of_nonneg_left hη1 hD0
  have h3 : D * (1 / 2) ≤ (C * η * (C * β) + C * θ) * X := by nlinarith
  have h4 : C * η * (C * β) ≤ ε₀ / 4 := by
    have : C * η * (C * β) ≤ C ^ 2 * (β + 1) * η := by
      have := mul_nonneg (mul_nonneg (sq_nonneg C) hη0) hX
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C) hη0) (le_refl (0:ℝ)), sq_nonneg C, hη0]
    linarith
  have h5 : C * θ ≤ ε₀ / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add h4 h5) hX]

/-- One chart `Υ`, with `DΥ(0) = r • B π ∘ T0` invertible, serves all frames `π'` near `π`. -/
theorem local_cover {P : Type*} [TopologicalSpace P] {a : P → 𝕍} {B : P → 𝒬 →L[ℝ] 𝕍}
    (ha : Continuous a) (hB : Continuous B) {Υ : 𝕎 → 𝕍} (hΥ : ContDiffAt ℝ ∞ Υ 0) {r : ℝ} (hr : 0 < r)
    {π : P} (hΥ0 : Υ 0 = a π) (hD : ∀ u : 𝕎, fderiv ℝ Υ 0 u = r • B π (T0 u))
    (hbij : Function.Bijective (fderiv ℝ Υ 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ π' in 𝓝 π, ∃ z : 𝕎, ‖z‖ < δ ∧ Υ z = a π' ∧
      ∀ (x : 𝔼) (u : 𝕎), fderiv ℝ Υ z u = B π' (x, 0) → u ≠ 0 → ‖(T0 u).2‖ < δ * ‖(T0 u).1‖ := by
  set A0 : 𝕎 →L[ℝ] 𝕍 := fderiv ℝ Υ 0 with hA0
  have hker : LinearMap.ker (A0 : 𝕎 →ₗ[ℝ] 𝕍) = ⊥ := LinearMap.ker_eq_bot.2 hbij.1
  have hrange : LinearMap.range (A0 : 𝕎 →ₗ[ℝ] 𝕍) = ⊤ := LinearMap.range_eq_top.2 hbij.2
  let e0 : 𝕎 ≃L[ℝ] 𝕍 := ContinuousLinearEquiv.ofBijective A0 hker hrange
  have he0 : ∀ v, e0 v = A0 v := fun v => rfl
  set C : ℝ := ‖(e0.symm : 𝕍 →L[ℝ] 𝕎)‖ + 1 with hCdef
  have hCpos : 0 < C := by positivity
  have hC : ∀ y : 𝕍, ‖e0.symm y‖ ≤ C * ‖y‖ := fun y => by
    have := (e0.symm : 𝕍 →L[ℝ] 𝕎).le_opNorm y
    have h0 := norm_nonneg y
    simp only [ContinuousLinearEquiv.coe_coe] at this
    nlinarith
  set Tn : ℝ := ‖(T0 : 𝕎 →L[ℝ] 𝒬)‖ with hTn
  have hTn0 : 0 ≤ Tn := by rw [hTn]; exact ContinuousLinearMap.opNorm_nonneg _
  set β : ℝ := ‖B π‖ with hβdef
  have hβ0 : 0 ≤ β := by rw [hβdef]; exact ContinuousLinearMap.opNorm_nonneg _
  set ε₀ : ℝ := δ / (2 * r * (Tn + 1) * (1 + δ)) with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hε₀b : Tn * ε₀ * (1 + δ) < δ / r := by
    have h1 : Tn * ε₀ * (1 + δ) = Tn * (δ / (2 * r * (Tn + 1))) := by
      rw [hε₀]; field_simp
    rw [h1]
    have h2 : Tn * (δ / (2 * r * (Tn + 1))) = (δ / r) * (Tn / (2 * (Tn + 1))) := by
      field_simp
    rw [h2]
    have h3 : Tn / (2 * (Tn + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h4 : 0 < δ / r := by positivity
    nlinarith
  set η : ℝ := min (1 / (2 * C)) (ε₀ / (4 * C ^ 2 * (β + 1))) with hηdef
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : C * η ≤ 1 / 2 := by
    calc C * η ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCpos.le
      _ = 1 / 2 := by field_simp
  have hη2 : 4 * C ^ 2 * (β + 1) * η ≤ ε₀ := by
    calc 4 * C ^ 2 * (β + 1) * η ≤ 4 * C ^ 2 * (β + 1) * (ε₀ / (4 * C ^ 2 * (β + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε₀ := by field_simp
  set θ : ℝ := ε₀ / (4 * C) with hθdef
  have hθpos : 0 < θ := by positivity
  have hθ : 4 * C * θ ≤ ε₀ := by rw [hθdef]; field_simp; exact le_refl _
  -- continuity of the derivative at `0`
  have hcf : ContinuousAt (fderiv ℝ Υ) 0 := (hΥ.fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨ζ₁, hζ₁, hζ₁b⟩ := Metric.continuousAt_iff.1 hcf η hηpos
  set ζ : ℝ := min δ ζ₁ with hζ
  have hζpos : 0 < ζ := lt_min hδ hζ₁
  -- inverse function theorem
  have hstrict : HasStrictFDerivAt Υ A0 0 := hΥ.hasStrictFDerivAt (by simp)
  have hmap : Filter.map Υ (𝓝 0) = 𝓝 (Υ 0) := hstrict.map_nhds_eq_of_surj hrange
  have himg : Υ '' Metric.ball (0 : 𝕎) ζ ∈ 𝓝 (a π) := by
    have : Υ '' Metric.ball (0 : 𝕎) ζ ∈ Filter.map Υ (𝓝 0) :=
      Filter.image_mem_map (Metric.ball_mem_nhds _ hζpos)
    rwa [hmap, hΥ0] at this
  have ev1 : ∀ᶠ π' in 𝓝 π, a π' ∈ Υ '' Metric.ball (0 : 𝕎) ζ := ha.continuousAt.eventually_mem himg
  have hnb : Metric.ball (B π) θ ∈ 𝓝 (B π) := Metric.ball_mem_nhds (B π) hθpos
  have ev2 : ∀ᶠ π' in 𝓝 π, B π' ∈ Metric.ball (B π) θ :=
    hB.continuousAt.eventually_mem hnb
  filter_upwards [ev1, ev2] with π' h1 h2
  obtain ⟨z, hz, hzeq⟩ := h1
  have hzn : ‖z‖ < ζ := mem_ball_zero_iff.1 hz
  refine ⟨z, lt_of_lt_of_le hzn (min_le_left _ _), hzeq, ?_⟩
  have hAz : ‖fderiv ℝ Υ z - A0‖ < η := by
    have := hζ₁b (x := z) (by rw [dist_zero_right]; exact lt_of_lt_of_le hzn (min_le_right _ _))
    rwa [dist_eq_norm] at this
  have hBd : ‖B π' - B π‖ < θ := by
    have h3 := (mem_ball_iff_norm (a := B π) (b := B π')).1 h2
    exact h3
  intro x u hu hne
  set e : 𝒬 := (x, 0) with hedef
  have hee : ‖e‖ = ‖x‖ := by simp [hedef, Prod.norm_def]
  -- the reference vector
  set u0 : 𝕎 := e0.symm (B π e) with hu0def
  have hu0A : A0 u0 = B π e := by
    rw [← he0]; exact e0.apply_symm_apply _
  obtain ⟨w, -, hwT⟩ := exists_T0_eq (n := n) x
  have hu1 : A0 (r⁻¹ • w) = B π e := by
    rw [hA0, hD, map_smul, hwT, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hu0eq : u0 = r⁻¹ • w := hbij.1 (hu0A.trans hu1.symm)
  have hT0u0 : T0 u0 = (r⁻¹ • x, 0) := by
    rw [hu0eq, map_smul, hwT]; simp
  have hT0u0n : ‖(T0 u0).1‖ = r⁻¹ * ‖x‖ := by
    rw [hT0u0]; simp [norm_smul, abs_of_pos hr]
  have hT0u02 : (T0 u0).2 = 0 := by rw [hT0u0]
  -- the difference
  set dd : 𝕎 := u - u0 with hdd
  have hA0dd : A0 dd = (A0 - fderiv ℝ Υ z) u + (B π' - B π) e := by
    rw [hdd, map_sub, hu0A]
    have : B π' e = fderiv ℝ Υ z u := hu.symm
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, this]
    abel
  have hDb : ‖dd‖ ≤ C * (η * ‖u‖ + θ * ‖x‖) := by
    have h1 : ‖dd‖ ≤ C * ‖A0 dd‖ := by
      have := hC (A0 dd)
      rwa [← he0, e0.symm_apply_apply] at this
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
    rw [hA0dd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine ((A0 - fderiv ℝ Υ z).le_opNorm u).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hAz.le (norm_nonneg _)
    · refine ((B π' - B π).le_opNorm e).trans ?_
      rw [hee]
      exact mul_le_mul_of_nonneg_right hBd.le (norm_nonneg _)
  have hNu : ‖u‖ ≤ ‖u0‖ + ‖dd‖ := by
    have : u = u0 + dd := by rw [hdd]; abel
    calc ‖u‖ = ‖u0 + dd‖ := by rw [← this]
      _ ≤ ‖u0‖ + ‖dd‖ := norm_add_le _ _
  have hN0 : ‖u0‖ ≤ C * (β * ‖x‖) := by
    refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
    refine ((B π).le_opNorm e).trans ?_
    rw [hee]
  have hDle : ‖dd‖ ≤ ε₀ * ‖x‖ :=
    slope_est_aux hCpos hηpos.le hη1 hη2 hθ hβ0 (norm_nonneg _) (norm_nonneg _) hDb hNu hN0
  -- `x ≠ 0`
  have hx : 0 < ‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · exfalso
      have hx0 : x = 0 := norm_eq_zero.1 h0.symm
      have hd0 : ‖dd‖ ≤ 0 := by rw [← h0] at hDle; simpa using hDle
      have hdd0 : dd = 0 := norm_le_zero_iff.1 hd0
      have hu0z : u0 = 0 := by
        rw [hu0def, hedef, hx0]; simp [Prod.mk_zero_zero]
      apply hne
      have : u = u0 + dd := by rw [hdd]; abel
      rw [this, hdd0, hu0z, add_zero]
    · exact h0
  -- the slope
  have hT0d : ‖T0 dd‖ ≤ Tn * ‖dd‖ := (T0 : 𝕎 →L[ℝ] 𝒬).le_opNorm dd
  have hTd : ‖T0 dd‖ ≤ Tn * ε₀ * ‖x‖ := by
    calc ‖T0 dd‖ ≤ Tn * ‖dd‖ := hT0d
      _ ≤ Tn * (ε₀ * ‖x‖) := mul_le_mul_of_nonneg_left hDle hTn0
      _ = Tn * ε₀ * ‖x‖ := by ring
  have hsplit : T0 u = T0 u0 + T0 dd := by rw [← map_add, hdd]; congr 1; abel
  have h2 : ‖(T0 u).2‖ ≤ Tn * ε₀ * ‖x‖ := by
    have : (T0 u).2 = (T0 dd).2 := by
      rw [hsplit, Prod.snd_add, hT0u02, zero_add]
    rw [this]
    exact (norm_snd_le _).trans hTd
  have h1 : r⁻¹ * ‖x‖ - Tn * ε₀ * ‖x‖ ≤ ‖(T0 u).1‖ := by
    have : (T0 u).1 = (T0 u0).1 + (T0 dd).1 := by rw [hsplit, Prod.fst_add]
    have h3 : ‖(T0 u0).1‖ ≤ ‖(T0 u).1‖ + ‖(T0 dd).1‖ := by
      calc ‖(T0 u0).1‖ = ‖(T0 u).1 - (T0 dd).1‖ := by rw [this]; congr 1; abel
        _ ≤ ‖(T0 u).1‖ + ‖(T0 dd).1‖ := norm_sub_le _ _
    have h4 : ‖(T0 dd).1‖ ≤ Tn * ε₀ * ‖x‖ := (norm_fst_le _).trans hTd
    linarith
  have hfin : Tn * ε₀ * ‖x‖ < δ * (r⁻¹ * ‖x‖ - Tn * ε₀ * ‖x‖) := by
    have h5 : δ * (r⁻¹ * ‖x‖ - Tn * ε₀ * ‖x‖) = (δ / r - δ * (Tn * ε₀)) * ‖x‖ := by
      field_simp
    rw [h5]
    exact mul_lt_mul_of_pos_right (by linarith [hε₀b]) hx
  calc ‖(T0 u).2‖ ≤ Tn * ε₀ * ‖x‖ := h2
    _ < δ * (r⁻¹ * ‖x‖ - Tn * ε₀ * ‖x‖) := hfin
    _ ≤ δ * ‖(T0 u).1‖ := mul_le_mul_of_nonneg_left h1 hδ.le

end Local

end CWFlow.AK
