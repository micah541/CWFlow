import CWFlow.Extension.LimitT
import CWFlow.Tier3.TimeGraphFlowH
import CWFlow.AK.NormalFlowAKAlg

/-!
# A chart extension at the final time, in Darboux data (tier 3, P14l-b)

Variable-`h` version of `Extension/LimitT.lean`.  Let `d` be almost Kähler data on `O ⊆ 𝕎 = ℝⁿ × ℝⁿ` (the
chart `Yfam` of a flow in a Darboux net chart has the velocity `κ • velH d Y_t`, `cgf_hasDerivAt_Y`).  If `Y` is smooth
on `[t₁, T] × B̄₂`, the slices `Y_t` (`t₁ < t < T`) are Lagrangian immersions of `B₂` with values in a closed set
`K ⊆ O`, `‖L D Y_t − 1‖ ≤ 1/8` and `∂ₜ Y = κ • velH d Y_t` on `(t₁, T)`, then the same holds at `t = T`
(`limit_chart_at_T_AK`).

The new ingredient is the continuity of `t ↦ velH d (Y_t) y` at `T` (`ltA_*`): there the extension of `Y` beyond `T` is
not Lagrangian, so `potH` is replaced by the jet formula `PotH` (`ltA_potT`), which is smooth wherever `Y_t ∈ O` and
`DY_t` is injective, and agrees with `potH` on Lagrangian slices.
-/

open Metric Set Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace Matrix

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### The smooth extension of a family -/

theorem ltA_ext {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {t₁ T : ℝ} (hT : t₁ < T) {Y : ℝ × 𝔼 → W}
    (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) 2)) {y₀ : 𝔼} (hy₀ : y₀ ∈ ball (0 : 𝔼) 2) :
    ∃ (Yt : ℝ × 𝔼 → W) (U : Set 𝔼), IsOpen U ∧ y₀ ∈ U ∧ ContDiffOn ℝ ∞ Yt (univ ×ˢ U) ∧
      ∀ t ∈ Icc t₁ T, ∀ z ∈ U, Yt (t, z) = Y (t, z) := by
  have hmem : y₀ ∈ interior (closedBall (0 : 𝔼) 2) := by
    rw [interior_closedBall _ (by norm_num)]; exact hy₀
  have hg : ContDiffOn ℝ ∞ (Function.uncurry (fun (t : ℝ) (z : 𝔼) => Y (t + t₁, z)))
      (Icc (0 : ℝ) (T - t₁) ×ˢ closedBall (0 : 𝔼) 2) := by
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × 𝔼 => ((p.1 + t₁ : ℝ), p.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    refine hY.comp hmap.contDiffOn ?_
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hz⟩
  obtain ⟨gext, V₀, hV₀, hgsm, hgeq⟩ := DifferentialGeometry.Analysis.borel_interval_extend_param
    (fun (t : ℝ) (z : 𝔼) => Y (t + t₁, z)) (T - t₁) (by linarith)
    (closedBall (0 : 𝔼) 2) y₀ hmem hg
  refine ⟨fun q => gext (q.1 - t₁) q.2, interior V₀, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hV₀, ?_, ?_⟩
  · have hmap : ContDiff ℝ ∞ (fun p : ℝ × 𝔼 => ((p.1 - t₁ : ℝ), p.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    refine hgsm.comp hmap.contDiffOn ?_
    rintro ⟨s, z⟩ ⟨-, hz⟩
    exact ⟨mem_univ _, interior_subset hz⟩
  · intro t ht z hz
    have := hgeq (t - t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩ z (interior_subset hz)
    simp only
    rw [this]
    simp

/-! ### The velocity through the jet formula -/

/-- The potential through the jet formula `PotH`; smooth wherever `w ∈ O` and `D w_t` is injective. -/
noncomputable def ltA_potT (d : AKData (Fin n ⊕ Fin n)) (w : ℝ × 𝔼 → 𝕎) (p : ℝ × 𝔼) : ℝ :=
  PotH d (jet2 (fun z => w (p.1, z)) p.2) (iteratedFDeriv ℝ 3 (fun z => w (p.1, z)) p.2)

theorem ltA_contDiffOn_potT {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O)
    {S : Set (ℝ × 𝔼)} (hS : IsOpen S) {w : ℝ × 𝔼 → 𝕎} (hw : ContDiffOn ℝ ∞ w S)
    (hO : ∀ p ∈ S, w p ∈ O) (hinj : ∀ p ∈ S, Function.Injective (tf_sd w p)) :
    ContDiffOn ℝ ∞ (ltA_potT d w) S := by
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => jet2 (fun z => w (p.1, z)) p.2) S :=
    (hw.congr fun p _ => rfl).prodMk
      ((tfh_slice_iter hS hw 1).prodMk (tfh_slice_iter hS hw 2))
  have hR := tfh_slice_iter hS hw 3
  intro p hp
  have hinj' : Function.Injective (fun v => (jet2 (fun z => w (p.1, z)) p.2).2.1 ![v]) := by
    intro v v' h
    apply hinj p hp
    simpa [jet2, tf_sd] using h
  have hPot := contDiffAt_PotH (p := jet2 (fun z => w (p.1, z)) p.2) hd (hO p hp) hinj'
    (iteratedFDeriv ℝ 3 (fun z => w (p.1, z)) p.2)
  exact hPot.comp_contDiffWithinAt p ((hJ p hp).prodMk (hR p hp))

/-- The induced metric is positive definite on an immersion with values in `O`. -/
theorem ltA_gH_posdef {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O) {X : 𝔼 → 𝕎} {x : 𝔼}
    (hXO : X x ∈ O) (hinj : Function.Injective (fderiv ℝ X x)) : (gH d X x).PosDef := by
  set B : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.of fun i a => dXi X x a i with hB
  have hg : gH d X x = Bᴴ * d.h (X x) * B := by
    ext a b
    simp only [gH, Matrix.mul_apply, Matrix.conjTranspose_apply, hB, Matrix.of_apply, star_trivial,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hinjB : Function.Injective B.mulVec := by
    have key : ∀ v : Fin n → ℝ, fderiv ℝ X x (WithLp.toLp 2 v) = WithLp.toLp 2 (B.mulVec v) := by
      intro v
      ext i
      rw [iv_jac_apply X x (WithLp.toLp 2 v) i]
      simp [Matrix.mulVec, dotProduct, hB, jacW, dXi]
    intro v w hvw
    have := hinj (a₁ := WithLp.toLp 2 v) (a₂ := WithLp.toLp 2 w) (by rw [key, key, hvw])
    simpa using congrArg (fun u => u.ofLp) this
  rw [hg]
  exact (hd.h_pos _ hXO).conjTranspose_mul_mul_same hinjB

/-- The velocity with `potH` replaced by `ltA_potT`. -/
noncomputable def ltA_velT (d : AKData (Fin n ⊕ Fin n)) (w : ℝ × 𝔼 → 𝕎) (p : ℝ × 𝔼) : 𝕎 :=
  WithLp.toLp 2 fun i => ∑ k, d.J (w p) i k *
    ∑ a, ∑ b, dXi (fun z => w (p.1, z)) p.2 a k * (gH d (fun z => w (p.1, z)) p.2)⁻¹ a b *
      tf_sd (ltA_potT d w) p (ebn b)

theorem ltA_contDiffOn_velT {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O)
    {S : Set (ℝ × 𝔼)} (hS : IsOpen S) {w : ℝ × 𝔼 → 𝕎} (hw : ContDiffOn ℝ ∞ w S)
    (hO : ∀ p ∈ S, w p ∈ O) (hinj : ∀ p ∈ S, Function.Injective (tf_sd w p)) :
    ContDiffOn ℝ ∞ (ltA_velT d w) S := by
  have hP := ltA_contDiffOn_potT hd hS hw hO hinj
  have hdX : ∀ (a : Fin n) (k : Fin n ⊕ Fin n), ContDiffOn ℝ ∞
      (fun p : ℝ × 𝔼 => dXi (fun z => w (p.1, z)) p.2 a k) S := fun a k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
      ((tf_sd_smooth hS hw).clm_apply (contDiffOn_const (c := ebn a)))
  have hh : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => d.h (w p) i j) S := fun i j =>
    (hd.smooth_h i j).comp hw hO
  have hg : ∀ a b, ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => gH d (fun z => w (p.1, z)) p.2 a b) S := by
    intro a b
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((hh i j).mul (hdX a i)).mul (hdX b j)
  have hdet : ∀ p ∈ S, (gH d (fun z => w (p.1, z)) p.2).det ≠ 0 := fun p hp =>
    (ltA_gH_posdef hd (hO p hp) (hinj p hp)).det_pos.ne'
  have hgi : ∀ a b, ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => (gH d (fun z => w (p.1, z)) p.2)⁻¹ a b) S := by
    intro a b
    have : ∀ p : ℝ × 𝔼, (gH d (fun z => w (p.1, z)) p.2)⁻¹ a b =
        ((gH d (fun z => w (p.1, z)) p.2).det)⁻¹ * (gH d (fun z => w (p.1, z)) p.2).adjugate a b := by
      intro p
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    simp only [this]
    exact ((ims_contDiffOn_det hg).inv hdet).mul (ims_contDiffOn_adjugate hg a b)
  have hdp : ∀ b : Fin n, ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => tf_sd (ltA_potT d w) p (ebn b)) S :=
    fun b => (tf_sd_smooth hS hP).clm_apply (contDiffOn_const (c := ebn b))
  refine contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun i => ?_
  show ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => ∑ k, d.J (w p) i k *
    ∑ a, ∑ b, dXi (fun z => w (p.1, z)) p.2 a k * (gH d (fun z => w (p.1, z)) p.2)⁻¹ a b *
      tf_sd (ltA_potT d w) p (ebn b)) S
  refine ContDiffOn.sum fun k _ => ?_
  refine ((hd.smooth_J i k).comp hw hO).mul ?_
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hdX a k).mul (hgi a b)).mul (hdp b)

/-- On a Lagrangian slice, `velH` is `ltA_velT`. -/
theorem ltA_velH_eq {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O) {w : ℝ × 𝔼 → 𝕎}
    {t : ℝ} {X : 𝔼 → 𝕎} {Ω : Set 𝔼} (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hev : ∀ z ∈ Ω, X =ᶠ[nhds z] fun y => w (t, y)) {y : 𝔼} (hy : y ∈ Ω) :
    velH d X y = ltA_velT d w (t, y) := by
  have hpot : potH d X =ᶠ[nhds y] fun z => ltA_potT d w (t, z) := by
    filter_upwards [hX.isOpen.mem_nhds hy] with z hz
    rw [potH_eq_PotH hd hX hXO hz]
    unfold ltA_potT jet2
    have h := hev z hz
    simp only [h.eq_of_nhds, (Filter.EventuallyEq.iteratedFDeriv ℝ h 1).eq_of_nhds,
      (Filter.EventuallyEq.iteratedFDeriv ℝ h 2).eq_of_nhds,
      (Filter.EventuallyEq.iteratedFDeriv ℝ h 3).eq_of_nhds]
  have hsl : (fun z => w (t, z)) =ᶠ[nhds y] X := (hev y hy).symm
  unfold velH ltA_velT
  simp only [hpot.fderiv_eq, gH_congr (hev y hy), dXi_congr (hev y hy), (hev y hy).eq_of_nhds]
  rfl

theorem ltA_isLagH_congr {d : AKData (Fin n ⊕ Fin n)} {X X' : 𝔼 → 𝕎} {Ω Ω' : Set 𝔼}
    (hX : IsLagH d X Ω) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (heq : ∀ z ∈ Ω', X' z = X z) :
    IsLagH d X' Ω' := by
  have hev : ∀ z ∈ Ω', X' =ᶠ[nhds z] X := fun z hz => by
    filter_upwards [hΩ'.mem_nhds hz] with y hy using heq y hy
  refine ⟨hΩ', (hX.smooth.mono hsub).congr heq, fun z hz => ?_, fun z hz a b => ?_⟩
  · rw [(hev z hz).fderiv_eq]
    exact hX.inj z (hsub hz)
  · have h1 := hX.lag z (hsub hz) a b
    simp only [dXi_congr (hev z hz), (hev z hz).eq_of_nhds]
    exact h1

/-! ### Phase 1: the bound and the Lagrangian condition at `T` -/

theorem ltA_lag_at_T {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O) {K : Set 𝕎}
    (hKc : IsClosed K) (hKO : K ⊆ O) {t₁ T : ℝ} (hT : t₁ < T) {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) 2)) (L : 𝕎 →L[ℝ] 𝔼)
    (hq : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      ‖L ∘L fderiv ℝ (fun y' => Y (t, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8)
    (hlag : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2, ∀ a b,
      ∑ k, ∑ l, d.om (Y (t, y)) k l * dXi (fun y' => Y (t, y')) y a k *
        dXi (fun y' => Y (t, y')) y b l = 0)
    (hYK : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2, Y (t, y) ∈ K) :
    ∀ y ∈ ball (0 : 𝔼) 2,
      ‖L ∘L fderiv ℝ (fun y' => Y (T, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      Y (T, y) ∈ K ∧
      (∀ a b, ∑ k, ∑ l, d.om (Y (T, y)) k l * dXi (fun y' => Y (T, y')) y a k *
        dXi (fun y' => Y (T, y')) y b l = 0) := by
  intro y₀ hy₀
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr hT.le
  obtain ⟨Yt, U, hUo, hyU, hYtsm, hagree⟩ := ltA_ext hT hY hy₀
  have hOopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hUo
  have hslice : ∀ t ∈ Icc t₁ T, (fun y => Yt (t, y)) =ᶠ[nhds y₀] fun y => Y (t, y) := by
    intro t ht
    filter_upwards [hUo.mem_nhds hyU] with z hz using hagree t ht z hz
  have hDeq : ∀ t ∈ Icc t₁ T, tf_sd Yt (t, y₀) = fderiv ℝ (fun y' => Y (t, y')) y₀ :=
    fun t ht => (hslice t ht).fderiv_eq
  have hOnhds : ∀ t : ℝ, (univ : Set ℝ) ×ˢ U ∈ nhds (t, y₀) :=
    fun t => hOopen.mem_nhds ⟨mem_univ _, hyU⟩
  have hDsm : ContDiffOn ℝ ∞ (tf_sd Yt) ((univ : Set ℝ) ×ˢ U) := tf_sd_smooth hOopen hYtsm
  have hDcont : ContinuousAt (fun t : ℝ => tf_sd Yt (t, y₀)) T :=
    (hDsm.continuousOn.continuousAt (hOnhds T)).comp (f := fun t : ℝ => (t, y₀))
      (continuous_id.prodMk continuous_const).continuousAt
  have hLD : ContinuousAt (fun t : ℝ => L ∘L tf_sd Yt (t, y₀)) T :=
    ContinuousAt.clm_comp continuousAt_const hDcont
  have hne : (nhdsWithin T (Ioo t₁ T)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]; exact hTt
  have hYcont : ContinuousAt (fun t : ℝ => Yt (t, y₀)) T :=
    (hYtsm.continuousOn.continuousAt (hOnhds T)).comp (f := fun t : ℝ => (t, y₀))
      (continuous_id.prodMk continuous_const).continuousAt
  have hYTK : Y (T, y₀) ∈ K := by
    have : Yt (T, y₀) ∈ K := by
      refine hKc.mem_of_tendsto (b := nhdsWithin T (Ioo t₁ T))
        (hYcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hagree t (Ioo_subset_Icc_self ht) y₀ hyU]
      exact hYK t ht y₀ hy₀
    rwa [hagree T hTt y₀ hyU] at this
  refine ⟨?_, hYTK, ?_⟩
  · rw [← hDeq T hTt]
    refine lt_le_at_end hT (f := fun t => ‖L ∘L tf_sd Yt (t, y₀) - ContinuousLinearMap.id ℝ _‖) ?_ ?_
    · exact (hLD.sub continuousAt_const).norm
    · intro t ht
      rw [hDeq t (Ioo_subset_Icc_self ht)]
      exact hq t ht y₀ hy₀
  · intro a b
    have hYTO : Yt (T, y₀) ∈ O := by rw [hagree T hTt y₀ hyU]; exact hKO hYTK
    have hOmc : ∀ k l, ContinuousAt (fun t : ℝ => d.om (Yt (t, y₀)) k l) T := fun k l =>
      ContinuousAt.comp (f := fun t : ℝ => Yt (t, y₀)) (g := fun y : 𝕎 => d.om y k l)
        ((hd.smooth_om k l).continuousOn.continuousAt (hd.isOpen.mem_nhds hYTO)) hYcont
    have hDk : ∀ a k, ContinuousAt (fun t : ℝ => tf_sd Yt (t, y₀) (ebn a) k) T := fun a k =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).comp
        (hDcont.clm_apply continuousAt_const)
    set f : ℝ → ℝ := fun t => ∑ k, ∑ l, d.om (Yt (t, y₀)) k l * tf_sd Yt (t, y₀) (ebn a) k *
      tf_sd Yt (t, y₀) (ebn b) l with hf
    have hc : ContinuousAt f T :=
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
        ((hOmc k l).mul (hDk a k)).mul (hDk b l)
    have hfY : ∀ t ∈ Icc t₁ T, f t = ∑ k, ∑ l, d.om (Y (t, y₀)) k l *
        dXi (fun y' => Y (t, y')) y₀ a k * dXi (fun y' => Y (t, y')) y₀ b l := by
      intro t ht
      simp only [hf, hagree t ht y₀ hyU, hDeq t ht]
      rfl
    have h0 : ∀ t ∈ Ioo t₁ T, f t = 0 := fun t ht => by
      rw [hfY t (Ioo_subset_Icc_self ht)]
      exact hlag t ht y₀ hy₀ a b
    rw [← hfY T hTt]
    refine le_antisymm (lt_le_at_end hT hc (c := 0) fun t ht => (h0 t ht).le) ?_
    have := lt_le_at_end hT hc.neg (c := 0) fun t ht => by simp [h0 t ht]
    simpa using this

/-! ### The main theorem -/

theorem limit_chart_at_T_AK {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O) {K : Set 𝕎}
    (hKc : IsClosed K) (hKO : K ⊆ O) (κ : ℝ) {t₁ T : ℝ} (hT : t₁ < T) {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) 2)) (L : 𝕎 →L[ℝ] 𝔼)
    (hq : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      ‖L ∘L fderiv ℝ (fun y' => Y (t, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8)
    (hX : ∀ t ∈ Ioo t₁ T, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) 2))
    (hYK : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2, Y (t, y) ∈ K)
    (hvel : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      HasDerivAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (t, y')) y) t) :
    IsLagH d (fun y => Y (T, y)) (ball (0 : 𝔼) 2) ∧
    ∀ y ∈ ball (0 : 𝔼) 2, Y (T, y) ∈ K ∧
      ‖L ∘L fderiv ℝ (fun y' => Y (T, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      HasDerivWithinAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (T, y')) y) (Icc t₁ T) T := by
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr hT.le
  have h1 := ltA_lag_at_T hd hKc hKO hT hY L hq
    (fun t ht y hy a b => (hX t ht).lag y hy a b) hYK
  have hLagT : IsLagH d (fun y => Y (T, y)) (ball (0 : 𝔼) 2) := by
    refine ⟨isOpen_ball, ?_, fun y hy => ?_, fun y hy a b => (h1 y hy).2.2 a b⟩
    · refine hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn ?_
      intro u hu
      exact ⟨hTt, ball_subset_closedBall hu⟩
    · exact lt_inj_of_bound L _ (lt_of_le_of_lt (h1 y hy).1 (by norm_num))
  refine ⟨hLagT, fun y₀ hy₀ => ⟨(h1 y₀ hy₀).2.1, (h1 y₀ hy₀).1, ?_⟩⟩
  obtain ⟨Yt, U, hUo, hyU, hYtsm, hagree⟩ := ltA_ext hT hY hy₀
  have hOopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hUo
  have hslice : ∀ t ∈ Icc t₁ T, (fun y => Yt (t, y)) =ᶠ[nhds y₀] fun y => Y (t, y) := by
    intro t ht
    filter_upwards [hUo.mem_nhds hyU] with z hz using hagree t ht z hz
  have hDeq : ∀ t ∈ Icc t₁ T, tf_sd Yt (t, y₀) = fderiv ℝ (fun y' => Y (t, y')) y₀ :=
    fun t ht => (hslice t ht).fderiv_eq
  have hOnhds : ∀ t : ℝ, (univ : Set ℝ) ×ˢ U ∈ nhds (t, y₀) :=
    fun t => hOopen.mem_nhds ⟨mem_univ _, hyU⟩
  have hDsm : ContDiffOn ℝ ∞ (tf_sd Yt) ((univ : Set ℝ) ×ˢ U) := tf_sd_smooth hOopen hYtsm
  -- the open set where `Yt ∈ O` and `L D Yt` is close to the identity
  set A : Set (ℝ × 𝔼) := ((univ : Set ℝ) ×ˢ U) ∩ Yt ⁻¹' O with hAdef
  have hAopen : IsOpen A := hYtsm.continuousOn.isOpen_inter_preimage hOopen hd.isOpen
  have hc2 : ContinuousOn (fun q => ‖L ∘L tf_sd Yt q - ContinuousLinearMap.id ℝ _‖)
      ((univ : Set ℝ) ×ˢ U) :=
    ((continuousOn_const.clm_comp hDsm.continuousOn).sub continuousOn_const).norm
  set S : Set (ℝ × 𝔼) := A ∩ (fun q => ‖L ∘L tf_sd Yt q - ContinuousLinearMap.id ℝ _‖) ⁻¹' Iio 1
    with hSdef
  have hSopen : IsOpen S :=
    (hc2.mono inter_subset_left).isOpen_inter_preimage hAopen isOpen_Iio
  have hTS : (T, y₀) ∈ S := by
    refine ⟨⟨⟨mem_univ _, hyU⟩, ?_⟩, ?_⟩
    · show Yt (T, y₀) ∈ O
      rw [hagree T hTt y₀ hyU]
      exact hKO (h1 y₀ hy₀).2.1
    · show ‖L ∘L tf_sd Yt (T, y₀) - ContinuousLinearMap.id ℝ _‖ < 1
      rw [hDeq T hTt]
      linarith [(h1 y₀ hy₀).1]
  have hinjS : ∀ q ∈ S, Function.Injective (tf_sd Yt q) := fun q hq => lt_inj_of_bound L _ hq.2
  have hvsm := ltA_contDiffOn_velT hd hSopen (hYtsm.mono fun q hq => hq.1.1) (fun q hq => hq.1.2)
    hinjS
  have hvcont : ContinuousAt (fun t : ℝ => ltA_velT d Yt (t, y₀)) T :=
    (hvsm.continuousOn.continuousAt (hSopen.mem_nhds hTS)).comp (f := fun t : ℝ => (t, y₀))
      (continuous_id.prodMk continuous_const).continuousAt
  -- on Lagrangian slices `velH = ltA_velT`
  have hveq : ∀ t ∈ Icc t₁ T, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) 2) →
      (∀ y ∈ ball (0 : 𝔼) 2, Y (t, y) ∈ K) →
      velH d (fun y' => Y (t, y')) y₀ = ltA_velT d Yt (t, y₀) := by
    intro t ht hL hK'
    have hL' := ltA_isLagH_congr hL (isOpen_ball.inter hUo) inter_subset_left (fun z _ => rfl)
    refine ltA_velH_eq hd hL' (fun x hx => hKO (hK' x hx.1)) (fun z hz => ?_) ⟨hy₀, hyU⟩
    filter_upwards [hUo.mem_nhds hz.2] with y hy using (hagree t ht y hy).symm
  set h : ℝ → 𝕎 := fun s => Yt (s, y₀) with hh
  have hhsm : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have h1' : ContDiffAt ℝ ∞ Yt (s, y₀) := hYtsm.contDiffAt (hOnhds s)
    exact h1'.comp s ((contDiff_id.prodMk contDiff_const).contDiffAt)
  have hhY : ∀ s ∈ Icc t₁ T, h s = Y (s, y₀) := fun s hs => hagree s hs y₀ hyU
  have hhd : ∀ t ∈ Ioo t₁ T, HasDerivAt h (κ • ltA_velT d Yt (t, y₀)) t := by
    intro t ht
    rw [← hveq t (Ioo_subset_Icc_self ht) (hX t ht) (hYK t ht)]
    refine (hvel t ht y₀ hy₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hhY s (Ioo_subset_Icc_self hs)
  have hne : (nhdsWithin T (Ioo t₁ T)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]; exact hTt
  have hlim : deriv h T = κ • ltA_velT d Yt (T, y₀) := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin T (Ioo t₁ T))
      ((hhsm.continuous_deriv (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hvcont.const_smul κ).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hhd t ht).deriv
  have hderivT : HasDerivAt h (κ • velH d (fun y' => Y (T, y')) y₀) T := by
    rw [hveq T hTt hLagT fun y hy => (h1 y hy).2.1, ← hlim]
    exact (hhsm.differentiable (by simp) T).hasDerivAt
  exact hderivT.hasDerivWithinAt.congr (fun s hs => (hhY s hs).symm) (hhY T hTt).symm

/-- info: 'CWFlow.AK.limit_chart_at_T_AK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limit_chart_at_T_AK

end CWFlow.AK
