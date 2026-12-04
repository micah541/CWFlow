import CWFlow.Tier3.ImmTensorsAK
import CWFlow.Extension.VolEvol

/-!
# First variation of the volume density in an almost Kähler chart (P14i, part 1: pointwise)

The variable-metric version of tier 1's `CWFlow/Extension/VolEvol.lean`. For a jointly smooth family
`Y_t : ℝⁿ → ℝ^ι` of Lagrangian immersions in almost Kähler data `d`, moving by `∂ₜ Y = velH d (Y t)`:

* `ve_compat`: metric compatibility of `chr`: `Dh(e)(u, w) = h(Γ(e,u), w) + h(u, Γ(e,w))`;
* `hasDerivAt_gH_slice`: `∂ₜ g_{ab} = -h(V, B_{ab}) - h(V, B_{ba})`, `V = ∂ₜ Y`, `B = BH`
  (the new ingredient compared with `ℂⁿ`: `h` varies along the curve `t ↦ Y t x`);
* `hasDerivAt_volH_slice`: `∂ₜ √det g = √det g · Σ g^{cd} μ_c ∂_d pot`;
* `sum_fderiv_fluxH`: `Σ_d ∂_d (vol g^{dc} μ_c) = vol · pot`;
* `hasDerivAt_volH_div`: `∂ₜ √det g = -pot² √det g + Σ_d ∂_d (pot · fluxH_d)`.
-/

open scoped ContDiff Matrix Topology RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-! ### The bilinear form and metric compatibility of `chr` -/

/-- `h_y(u, w) = uᵀ h(y) w`. -/
noncomputable def bilH (d : AKData ι) (y u w : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, ∑ j, d.h y i j * u i * w j

/-- `Γ_y(u, v)^k = Σ Γ^k_{ij} u^i v^j`. -/
noncomputable def GamH (d : AKData ι) (y u v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k => ∑ i, ∑ j, chr d y i j k * u i * v j

theorem bilH_add_right (d : AKData ι) (y u w w' : EuclideanSpace ℝ ι) :
    bilH d y u (w + w') = bilH d y u w + bilH d y u w' := by
  unfold bilH
  simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem bilH_add_left (d : AKData ι) (y u u' w : EuclideanSpace ℝ ι) :
    bilH d y (u + u') w = bilH d y u w + bilH d y u' w := by
  unfold bilH
  simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

section compat

variable {d : AKData ι} {Oa : Set (EuclideanSpace ℝ ι)}

theorem ve_pd_symm (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (i j k : ι) :
    pd (fun z => d.h z i j) y k = pd (fun z => d.h z j i) y k := by
  have hev : (fun z => d.h z i j) =ᶠ[𝓝 y] fun z => d.h z j i := by
    filter_upwards [hd.isOpen.mem_nhds hy] with z hz
    have := congrFun (congrFun (hd.h_symm z hz) i) j
    simpa [Matrix.transpose_apply] using this.symm
  unfold pd
  rw [hev.fderiv_eq]

theorem ve_h_symm (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (i j : ι) :
    d.h y i j = d.h y j i := by
  have := congrFun (congrFun (hd.h_symm y hy) i) j
  simpa [Matrix.transpose_apply] using this.symm

theorem ve_hinv_h (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (l q : ι) :
    ∑ m, d.h y m l * (d.h y)⁻¹ m q = if l = q then 1 else 0 := by
  have hU : IsUnit (d.h y).det := (Matrix.isUnit_iff_isUnit_det _).1 (hd.h_pos y hy).isUnit
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (d.h y) hU) l) q
  simp only [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun m _ => by rw [ve_h_symm hd hy m l]

theorem ve_sum3_cyc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ i, ∑ j, ∑ q, f i j q = ∑ q, ∑ i, ∑ j, f i j q := by
  calc ∑ i, ∑ j, ∑ q, f i j q = ∑ i, ∑ q, ∑ j, f i j q :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ i, ∑ j, f i j q := Finset.sum_comm

/-- The lowered Christoffel symbols. -/
theorem ve_bil_gam (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (a b w : EuclideanSpace ℝ ι) :
    bilH d y (GamH d y a b) w = ∑ i, ∑ j, ∑ l,
      ((pd (fun z => d.h z j l) y i + pd (fun z => d.h z i l) y j - pd (fun z => d.h z i j) y l) / 2) *
        a i * b j * w l := by
  set c : ι → ι → ι → ℝ := fun i j q =>
    (pd (fun z => d.h z j q) y i + pd (fun z => d.h z i q) y j - pd (fun z => d.h z i j) y q) / 2 with hc
  set T : ι → ℝ := fun q => ∑ i, ∑ j, c i j q * a i * b j with hT
  have hG : ∀ m, (GamH d y a b) m = ∑ q, (d.h y)⁻¹ m q * T q := by
    intro m
    show ∑ i, ∑ j, chr d y i j m * a i * b j = _
    simp only [chr, hc, hT, Finset.sum_mul, Finset.mul_sum]
    rw [ve_sum3_cyc]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hK : ∀ l, ∑ m, d.h y m l * (GamH d y a b) m = T l := by
    intro l
    simp only [hG, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ q, ∑ m, d.h y m l * ((d.h y)⁻¹ m q * T q) = (if l = q then 1 else 0) * T q := by
      intro q
      rw [← ve_hinv_h hd hy l q, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp only [this]
    simp
  have h1 : bilH d y (GamH d y a b) w = ∑ l, T l * w l := by
    unfold bilH
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hK l, Finset.sum_mul]
  rw [h1]
  simp only [hT, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- **Metric compatibility** of the Christoffel symbols `chr`:
`Dh(e)(u, w) = h(Γ(e, u), w) + h(u, Γ(e, w))`. -/
theorem ve_compat (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (e u w : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, fderiv ℝ (fun z => d.h z i j) y e * u i * w j =
      bilH d y (GamH d y e u) w + bilH d y u (GamH d y e w) := by
  have h1 : ∀ i j, fderiv ℝ (fun z => d.h z i j) y e = ∑ k, e k * pd (fun z => d.h z i j) y k := by
    intro i j
    rw [iv_lin_expand (fderiv ℝ (fun z => d.h z i j) y) e]
    simp [pd]
  have hsy : bilH d y u (GamH d y e w) = bilH d y (GamH d y e w) u := by
    unfold bilH
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [ve_h_symm hd hy i j]; ring
  rw [hsy, ve_bil_gam hd hy, ve_bil_gam hd hy]
  simp only [h1]
  set P : ι → ι → ι → ℝ := fun i j k => pd (fun z => d.h z i j) y k with hP
  have hPs : ∀ i j k, P i j k = P j i k := fun i j k => ve_pd_symm hd hy i j k
  have L : ∑ i, ∑ j, (∑ k, e k * P i j k) * u i * w j = ∑ k, ∑ i, ∑ j, e k * u i * w j * P i j k := by
    rw [← ve_sum3_cyc (fun i j k => e k * u i * w j * P i j k)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [L]
  have S2 : ∑ i, ∑ j, ∑ l, (P j l i + P i l j - P i j l) / 2 * e i * w j * u l =
      ∑ i, ∑ j, ∑ l, (P l j i + P i j l - P i l j) / 2 * e i * w l * u j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [S2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hPs l j i]
  ring

theorem bilH_symm (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (u w : EuclideanSpace ℝ ι) :
    bilH d y u w = bilH d y w u := by
  unfold bilH
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [ve_h_symm hd hy i j]; ring

theorem GamH_symm (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (u v : EuclideanSpace ℝ ι) :
    GamH d y u v = GamH d y v u := by
  ext k
  show ∑ i, ∑ j, chr d y i j k * u i * v j = ∑ i, ∑ j, chr d y i j k * v i * u j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : chr d y j i k = chr d y i j k := by
    unfold chr
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ve_pd_symm hd hy j i l]
    ring
  rw [this]; ring

theorem GamH_add_left (d : AKData ι) (y u u' v : EuclideanSpace ℝ ι) :
    GamH d y (u + u') v = GamH d y u v + GamH d y u' v := by
  ext k
  show ∑ i, ∑ j, chr d y i j k * (u + u') i * v j = ∑ i, ∑ j, chr d y i j k * u i * v j +
    ∑ i, ∑ j, chr d y i j k * u' i * v j
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [PiLp.add_apply]; ring

/-- `J u` as a vector. -/
noncomputable def JvH (d : AKData ι) (y u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ∑ k, d.J y i k * u k

theorem ve_bil_J (hd : IsAK d Oa) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oa) (u w : EuclideanSpace ℝ ι) :
    bilH d y (JvH d y u) w = ∑ k, ∑ l, d.om y k l * u k * w l := by
  unfold bilH JvH
  simp only [PiLp.toLp_apply, hd.om_eq y hy, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [ve_sum3_cyc (fun k l m => (d.J y) m k * d.h y m l * u k * w l)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

end compat

section vel

variable {d : AKData ι} {Oa : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

/-- `B_{ab}` as a vector. -/
noncomputable def BvH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k => BH d X x a b k

theorem BvH_eq (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    BvH d X x a b = fderiv ℝ (fderiv ℝ X) x (ebn a) (ebn b) +
      GamH d (X x) (fderiv ℝ X x (ebn a)) (fderiv ℝ X x (ebn b)) := by
  ext k
  show BH d X x a b k = _
  unfold BH
  rfl

theorem bilH_sum_smul {α : Type*} [Fintype α] (d : AKData ι) (y : EuclideanSpace ℝ ι) (c : α → ℝ)
    (v : α → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι) :
    bilH d y (∑ a, c a • v a) w = ∑ a, c a * bilH d y (v a) w := by
  unfold bilH
  have e : ∀ i j, d.h y i j * (∑ a, c a • v a) i * w j = ∑ a, c a * (d.h y i j * v a i * w j) := by
    intro i j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e, Finset.mul_sum]
  exact ve_sum3_cyc (fun i j a => c a * (d.h y i j * v a i * w j))

theorem velH_eq_sum (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) :
    velH d X x = ∑ a, (∑ b, (gH d X x)⁻¹ a b * fderiv ℝ (potH d X) x (ebn b)) •
      JvH d (X x) (fderiv ℝ X x (ebn a)) := by
  ext i
  simp only [velH, JvH, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [dXi, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The pairing of the velocity with a vector**: `h(velH, w) = Σ_a f^a ω(∂_a X, w)` with
`f^a = g^{ab} ∂_b pot`. -/
theorem ve_bil_vel (hd : IsAK d Oa) (hXO : X x ∈ Oa) (w : EuclideanSpace ℝ ι) :
    bilH d (X x) (velH d X x) w = ∑ a, (∑ b, (gH d X x)⁻¹ a b * fderiv ℝ (potH d X) x (ebn b)) *
      ∑ k, ∑ l, d.om (X x) k l * dXi X x a k * w l := by
  rw [velH_eq_sum, bilH_sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ve_bil_J hd hXO]
  rfl

end vel

/-! ### Slices of a family -/

section genslice

variable {G W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem ve_dXs_eq {Y : ℝ × G → W} {s : ℝ} {y : G} (hY : DifferentiableAt ℝ Y (s, y)) (v : G) :
    fderiv ℝ (fun y' => Y (s, y')) y v = fderiv ℝ Y (s, y) (0, v) := by
  rw [(vv_hasFDerivAt_slice_y hY).fderiv]
  simp

/-- The time derivative of `dX` of the slices is `D_y` of the time derivative. -/
theorem ve_hasDerivAt_dXs {Y : ℝ × G → W} {O : Set (ℝ × G)} (hO : IsOpen O) (hY : ContDiffOn ℝ ∞ Y O)
    {t : ℝ} {y : G} (hq : (t, y) ∈ O) (v : G) :
    HasDerivAt (fun s => fderiv ℝ (fun y' => Y (s, y')) y v)
      (fderiv ℝ (fun y' => deriv (fun s => Y (s, y')) t) y v) t := by
  have hCA : ∀ q ∈ O, ContDiffAt ℝ ∞ Y q := fun q hq' => hY.contDiffAt (hO.mem_nhds hq')
  have hDY : ∀ q ∈ O, DifferentiableAt ℝ Y q := fun q hq' => (hCA q hq').differentiableAt (by simp)
  have hYa := hCA _ hq
  have hdt : ∀ y', (t, y') ∈ O → deriv (fun s => Y (s, y')) t = fderiv ℝ Y (t, y') (1, 0) :=
    fun y' hy' => (vv_hasDerivAt_slice_t (hDY _ hy')).deriv
  have hnhd : {y' | (t, y') ∈ O} ∈ 𝓝 y :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
  have hev : (fun y' => deriv (fun s => Y (s, y')) t) =ᶠ[𝓝 y] fun y' => fderiv ℝ Y (t, y') (1, 0) := by
    filter_upwards [hnhd] with y' hy' using hdt y' hy'
  have hVv : fderiv ℝ (fun y' => deriv (fun s => Y (s, y')) t) y v =
      fderiv ℝ (fderiv ℝ Y) (t, y) (0, v) (1, 0) := by
    rw [hev.fderiv_eq]
    have h : HasFDerivAt (fun y' => fderiv ℝ Y (t, y') (1, 0)) _ y :=
      (vv_hasFDerivAt_apply hYa ((1 : ℝ), (0 : G))).comp y (hasFDerivAt_prodMk_right t y)
    rw [h.fderiv]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ Y (t, y) :=
    hYa.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hnhd2 : {s | (s, y) ∈ O} ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
  have h : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : G)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h2 := (vv_hasFDerivAt_apply hYa ((0 : ℝ), v)).comp_hasDerivAt t h
  have h3 : HasDerivAt (fun s => fderiv ℝ Y (s, y) (0, v))
      (fderiv ℝ (fderiv ℝ Y) (t, y) (1, 0) (0, v)) t := h2
  rw [hVv]
  rw [hsymm (1, 0) (0, v)] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hnhd2] with s hs using ve_dXs_eq (hDY _ hs) v

theorem ve_differentiableAt_Vf {Y : ℝ × G → W} {O : Set (ℝ × G)} (hO : IsOpen O)
    (hY : ContDiffOn ℝ ∞ Y O) {t : ℝ} {y : G} (hq : (t, y) ∈ O) :
    DifferentiableAt ℝ (fun y' => deriv (fun s => Y (s, y')) t) y := by
  have hCA : ∀ q ∈ O, ContDiffAt ℝ ∞ Y q := fun q hq' => hY.contDiffAt (hO.mem_nhds hq')
  have hDY : ∀ q ∈ O, DifferentiableAt ℝ Y q := fun q hq' => (hCA q hq').differentiableAt (by simp)
  have hnhd : {y' | (t, y') ∈ O} ∈ 𝓝 y :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
  have hev : (fun y' => deriv (fun s => Y (s, y')) t) =ᶠ[𝓝 y] fun y' => fderiv ℝ Y (t, y') (1, 0) := by
    filter_upwards [hnhd] with y' hy' using (vv_hasDerivAt_slice_t (hDY _ hy')).deriv
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact ((vv_hasFDerivAt_apply (hCA _ hq) ((1 : ℝ), (0 : G))).comp y
    (hasFDerivAt_prodMk_right t y)).differentiableAt

end genslice

/-- A jointly smooth family of Lagrangian immersions in almost Kähler data, moving by `velH`, on the open
set `O ⊆ ℝ × ℝⁿ`. -/
structure IsLagFlowH (d : AKData ι) (Oa : Set (EuclideanSpace ℝ ι))
    (Y : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (O : Set (ℝ × EuclideanSpace ℝ (Fin n))) :
    Prop where
  isOpen : IsOpen O
  smooth : ContDiffOn ℝ ∞ Y O
  mem : ∀ q ∈ O, Y q ∈ Oa
  inj : ∀ t y, (t, y) ∈ O → Function.Injective (fderiv ℝ (fun y' => Y (t, y')) y)
  lag : ∀ t y, (t, y) ∈ O → ∀ a b, ∑ k, ∑ l, d.om (Y (t, y)) k l *
    dXi (fun y' => Y (t, y')) y a k * dXi (fun y' => Y (t, y')) y b l = 0
  vel : ∀ t y, (t, y) ∈ O → HasDerivAt (fun s => Y (s, y)) (velH d (fun y' => Y (t, y')) y) t

section slice

variable {d : AKData ι} {Oa : Set (EuclideanSpace ℝ ι)}
  {Y : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {O : Set (ℝ × EuclideanSpace ℝ (Fin n))}

theorem IsLagFlowH.isLagH (hF : IsLagFlowH d Oa Y O) (t : ℝ) :
    IsLagH d (fun y' => Y (t, y')) {y | (t, y) ∈ O} where
  isOpen := hF.isOpen.preimage (continuous_const.prodMk continuous_id)
  smooth := hF.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => hy)
  inj y hy := hF.inj t y hy
  lag y hy a b := hF.lag t y hy a b

/-- `h(∇_a V, ∂_b Y) = -h(V, B_{ab})`, from differentiating `h(V, ∂_b Y) = 0` (the velocity is normal). -/
theorem ve_lag_deriv (hd : IsAK d Oa) (hF : IsLagFlowH d Oa Y O) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hq : (t, y) ∈ O) (a b : Fin n) :
    bilH d (Y (t, y)) (fderiv ℝ (fun y' => deriv (fun s => Y (s, y')) t) y (ebn a) +
        GamH d (Y (t, y)) (fderiv ℝ (fun y' => Y (t, y')) y (ebn a)) (velH d (fun y' => Y (t, y')) y))
      (fderiv ℝ (fun y' => Y (t, y')) y (ebn b)) =
      -bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y a b) := by
  have hLt := hF.isLagH t
  have hpt : Y (t, y) ∈ Oa := hF.mem _ hq
  set Xt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι := fun y' => Y (t, y') with hXt
  set Vf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι := fun y' => deriv (fun s => Y (s, y')) t
    with hVfdef
  have hVy : Vf y = velH d Xt y := (hF.vel t y hq).deriv
  have hΨ : ∀ y' : EuclideanSpace ℝ (Fin n), (t, y') ∈ O →
      bilH d (Xt y') (Vf y') (fderiv ℝ Xt y' (ebn b)) = 0 := by
    intro y' hy'O
    have h1 : Vf y' = velH d Xt y' := (hF.vel t y' hy'O).deriv
    rw [h1, ve_bil_vel hd (hF.mem _ hy'O)]
    refine Finset.sum_eq_zero fun a' _ => ?_
    have h0 : ∑ k, ∑ l, d.om (Xt y') k l * dXi Xt y' a' k * (fderiv ℝ Xt y' (ebn b)) l = 0 :=
      hF.lag t y' hy'O a' b
    rw [h0, mul_zero]
  set e : EuclideanSpace ℝ (Fin n) := ebn a with he
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s => y + s • e with hγdef
  have hγ : HasDerivAt γ e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    rw [one_smul] at this
    exact this
  have hγ0 : γ 0 = y := by simp [γ]
  have hXtd : DifferentiableAt ℝ Xt y := iv_diff hLt.isOpen hLt.smooth hq
  have hXa : ContDiffAt ℝ ∞ Xt y := iv_cd_X hLt hq
  have hXγ : HasDerivAt (Xt ∘ γ) (fderiv ℝ Xt y e) 0 := by
    have h1 : HasFDerivAt Xt (fderiv ℝ Xt y) (γ 0) := by rw [hγ0]; exact hXtd.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγ
  have hhh : ∀ i j, HasDerivAt (fun s => d.h (Xt (γ s)) i j)
      (fderiv ℝ (fun z => d.h z i j) (Xt y) (fderiv ℝ Xt y e)) 0 := by
    intro i j
    have h2 : HasFDerivAt (fun z => d.h z i j) (fderiv ℝ (fun z => d.h z i j) (Xt y)) (Xt (γ 0)) := by
      rw [hγ0]; exact (iv_diff hd.isOpen (hd.smooth_h i j) hpt).hasFDerivAt
    exact h2.comp_hasDerivAt 0 hXγ
  have hVγ : ∀ i, HasDerivAt (fun s => Vf (γ s) i) (fderiv ℝ Vf y e i) 0 := by
    intro i
    have h1 : HasFDerivAt Vf (fderiv ℝ Vf y) (γ 0) := by
      rw [hγ0]; exact (ve_differentiableAt_Vf hF.isOpen hF.smooth hq).hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (h1.comp_hasDerivAt 0 hγ)
  have huγ : ∀ j, HasDerivAt (fun s => fderiv ℝ Xt (γ s) (ebn b) j)
      (fderiv ℝ (fderiv ℝ Xt) y e (ebn b) j) 0 := by
    intro j
    have h4 : HasFDerivAt (fun q' => fderiv ℝ Xt q' (ebn b))
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (ebn b)).comp (fderiv ℝ (fderiv ℝ Xt) y)) (γ 0) := by
      rw [hγ0]; exact vv_hasFDerivAt_apply hXa (ebn b)
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 (h4.comp_hasDerivAt 0 hγ)
  have hφ := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => ∑ j, d.h (Xt (γ s)) i j * Vf (γ s) i * fderiv ℝ Xt (γ s) (ebn b) j)
    (A' := fun i => ∑ j, ((fderiv ℝ (fun z => d.h z i j) (Xt y) (fderiv ℝ Xt y e) * Vf (γ 0) i +
        d.h (Xt (γ 0)) i j * fderiv ℝ Vf y e i) * fderiv ℝ Xt (γ 0) (ebn b) j +
        (d.h (Xt (γ 0)) i j * Vf (γ 0) i) * fderiv ℝ (fderiv ℝ Xt) y e (ebn b) j))
    (x := (0 : ℝ)) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((hhh i j).mul (hVγ i)).mul (huγ j))
  have hev : (fun s => ∑ i, ∑ j, d.h (Xt (γ s)) i j * Vf (γ s) i * fderiv ℝ Xt (γ s) (ebn b) j) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ {y' | (t, y') ∈ O} :=
      hγ.continuousAt.eventually_mem (by rw [hγ0]; exact hLt.isOpen.mem_nhds hq)
    filter_upwards [h1] with s hs
    exact hΨ (γ s) hs
  have hzero := hφ.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  rw [hγ0] at hzero
  rw [hVy] at hzero
  have hcomp := ve_compat hd hpt (fderiv ℝ Xt y e) (velH d Xt y) (fderiv ℝ Xt y (ebn b))
  have hsum : ∑ i, ∑ j, ((fderiv ℝ (fun z => d.h z i j) (Xt y) (fderiv ℝ Xt y e) * velH d Xt y i +
        d.h (Xt y) i j * fderiv ℝ Vf y e i) * fderiv ℝ Xt y (ebn b) j +
        (d.h (Xt y) i j * velH d Xt y i) * fderiv ℝ (fderiv ℝ Xt) y e (ebn b) j) =
      (∑ i, ∑ j, fderiv ℝ (fun z => d.h z i j) (Y (t, y)) (fderiv ℝ Xt y e) * velH d Xt y i *
        fderiv ℝ Xt y (ebn b) j) + bilH d (Y (t, y)) (fderiv ℝ Vf y e) (fderiv ℝ Xt y (ebn b)) +
        bilH d (Y (t, y)) (velH d Xt y) (fderiv ℝ (fderiv ℝ Xt) y e (ebn b)) := by
    unfold bilH
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum] at hzero
  rw [BvH_eq, bilH_add_right, bilH_add_left]
  linarith

/-- **The time derivative of the induced metric**: `∂ₜ g_{ab} = -h(V, B_{ab}) - h(V, B_{ba})`,
`V = ∂ₜ Y = velH`. -/
theorem hasDerivAt_gH_slice (hd : IsAK d Oa) (hF : IsLagFlowH d Oa Y O) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hq : (t, y) ∈ O) (a b : Fin n) :
    HasDerivAt (fun s => gH d (fun y' => Y (s, y')) y a b)
      (-bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y a b) -
        bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y b a)) t := by
  have hpt : Y (t, y) ∈ Oa := hF.mem _ hq
  set Xt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι := fun y' => Y (t, y') with hXt
  set Vf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι := fun y' => deriv (fun s => Y (s, y')) t
    with hVfdef
  have hVy : Vf y = velH d Xt y := (hF.vel t y hq).deriv
  have hds : ∀ a i, HasDerivAt (fun s => dXi (fun y' => Y (s, y')) y a i) (fderiv ℝ Vf y (ebn a) i) t := by
    intro a i
    have h := ve_hasDerivAt_dXs hF.isOpen hF.smooth hq (ebn a)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  have hhd : ∀ i j, HasDerivAt (fun s => d.h (Y (s, y)) i j)
      (fderiv ℝ (fun z => d.h z i j) (Y (t, y)) (velH d Xt y)) t := by
    intro i j
    exact (iv_diff hd.isOpen (hd.smooth_h i j) hpt).hasFDerivAt.comp_hasDerivAt t (hF.vel t y hq)
  have hG : HasDerivAt (fun s => gH d (fun y' => Y (s, y')) y a b)
      (∑ i, ∑ j, ((fderiv ℝ (fun z => d.h z i j) (Y (t, y)) (velH d Xt y) * dXi Xt y a i +
          d.h (Y (t, y)) i j * fderiv ℝ Vf y (ebn a) i) * dXi Xt y b j +
        (d.h (Y (t, y)) i j * dXi Xt y a i) * fderiv ℝ Vf y (ebn b) j)) t := by
    unfold gH
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (((hhd i j).mul (hds a i)).mul (hds b j))
  refine hG.congr_deriv ?_
  have hsplit : ∑ i, ∑ j, ((fderiv ℝ (fun z => d.h z i j) (Y (t, y)) (velH d Xt y) * dXi Xt y a i +
          d.h (Y (t, y)) i j * fderiv ℝ Vf y (ebn a) i) * dXi Xt y b j +
        (d.h (Y (t, y)) i j * dXi Xt y a i) * fderiv ℝ Vf y (ebn b) j) =
      (∑ i, ∑ j, fderiv ℝ (fun z => d.h z i j) (Y (t, y)) (velH d Xt y) * (fderiv ℝ Xt y (ebn a)) i *
          (fderiv ℝ Xt y (ebn b)) j) +
        bilH d (Y (t, y)) (fderiv ℝ Vf y (ebn a)) (fderiv ℝ Xt y (ebn b)) +
        bilH d (Y (t, y)) (fderiv ℝ Xt y (ebn a)) (fderiv ℝ Vf y (ebn b)) := by
    unfold bilH dXi
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, ve_compat hd hpt (velH d Xt y) (fderiv ℝ Xt y (ebn a)) (fderiv ℝ Xt y (ebn b))]
  have h1 : bilH d (Y (t, y)) (fderiv ℝ Vf y (ebn a) +
        GamH d (Y (t, y)) (fderiv ℝ Xt y (ebn a)) (velH d Xt y)) (fderiv ℝ Xt y (ebn b)) =
      -bilH d (Y (t, y)) (velH d Xt y) (BvH d Xt y a b) := ve_lag_deriv hd hF hq a b
  have h2 : bilH d (Y (t, y)) (fderiv ℝ Vf y (ebn b) +
        GamH d (Y (t, y)) (fderiv ℝ Xt y (ebn b)) (velH d Xt y)) (fderiv ℝ Xt y (ebn a)) =
      -bilH d (Y (t, y)) (velH d Xt y) (BvH d Xt y b a) := ve_lag_deriv hd hF hq b a
  rw [bilH_add_left, GamH_symm hd hpt (fderiv ℝ Xt y (ebn a)) (velH d Xt y)] at h1
  rw [bilH_add_left, GamH_symm hd hpt (fderiv ℝ Xt y (ebn b)) (velH d Xt y)] at h2
  rw [bilH_symm hd hpt (fderiv ℝ Xt y (ebn a)) (GamH d (Y (t, y)) (velH d Xt y) (fderiv ℝ Xt y (ebn b))),
    bilH_symm hd hpt (fderiv ℝ Xt y (ebn a)) (fderiv ℝ Vf y (ebn b))]
  linarith

theorem ve_alg_sym (g β : Fin n → Fin n → ℝ) (hg : ∀ a b, g a b = g b a) :
    ∑ i, ∑ j, g j i * (-β i j - β j i) = -2 * ∑ i, ∑ j, g i j * β i j := by
  have h1 : ∑ i, ∑ j, g j i * β i j = ∑ i, ∑ j, g i j * β i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg j i]
  have h2 : ∑ i, ∑ j, g j i * β j i = ∑ i, ∑ j, g i j * β i j := Finset.sum_comm
  have h3 : ∑ i, ∑ j, g j i * (-β i j - β j i) =
      -(∑ i, ∑ j, g j i * β i j) - ∑ i, ∑ j, g j i * β j i := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h1, h2]; ring

/-- **The first variation of the volume density**: `∂ₜ √det g = √det g · g^{cd} μ_c ∂_d pot`. -/
theorem hasDerivAt_volH_slice (hd : IsAK d Oa) (hF : IsLagFlowH d Oa Y O) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hq : (t, y) ∈ O) :
    HasDerivAt (fun s => volH d (fun y' => Y (s, y')) y)
      (volH d (fun y' => Y (t, y')) y * ∑ c, ∑ e, (gH d (fun y' => Y (t, y')) y)⁻¹ c e *
        muH d (fun y' => Y (t, y')) y c * fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e)) t := by
  have hLt := hF.isLagH t
  have hXO : ∀ x ∈ {y | (t, y) ∈ O}, (fun y' => Y (t, y')) x ∈ Oa := fun x hx => hF.mem _ hx
  have hP := iv_gH_posdef hd hLt hXO hq
  have hpos : 0 < (gH d (fun y' => Y (t, y')) y).det := hP.det_pos
  have hsym : ∀ a b, (gH d (fun y' => Y (t, y')) y)⁻¹ a b = (gH d (fun y' => Y (t, y')) y)⁻¹ b a := fun a b => by
    simpa using (hP.inv.isHermitian.apply a b).symm
  have hF' := vv_hasFDerivAt_sqrt_det (M := fun s => gH d (fun y' => Y (s, y')) y)
    (M' := fun p r => (1 : ℝ →L[ℝ] ℝ).smulRight
      (-bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y p r) -
        bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y r p)))
    (fun p r => (hasDerivAt_gH_slice hd hF hq p r).hasFDerivAt) hpos
  refine HasDerivAt.congr_deriv hF'.hasDerivAt ?_
  simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, one_mul]
  simp only [vv_adj_eq _ hpos.ne']
  -- the pairing `h(V, B_{ab}) = Σ_c f^c C_{abc}`
  have hpair : ∀ a b, bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y a b) =
      ∑ c, (∑ e, (gH d (fun y' => Y (t, y')) y)⁻¹ c e * fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e)) * CH d (fun y' => Y (t, y')) y a b c := by
    intro a b
    rw [ve_bil_vel (X := (fun y' => Y (t, y'))) (x := y) hd (hF.mem _ hq)]
    rfl
  have hS := ve_alg_sym (fun a b => (gH d (fun y' => Y (t, y')) y)⁻¹ a b)
    (fun a b => bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y a b)) hsym
  have hmu : ∑ i, ∑ j, (gH d (fun y' => Y (t, y')) y)⁻¹ i j *
        bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y i j) =
      -∑ c, ∑ e, (gH d (fun y' => Y (t, y')) y)⁻¹ c e * muH d (fun y' => Y (t, y')) y c *
        fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e) := by
    obtain ⟨f, hf⟩ : ∃ f : Fin n → ℝ, ∀ c, f c = ∑ e, (gH d (fun y' => Y (t, y')) y)⁻¹ c e *
        fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e) := ⟨_, fun _ => rfl⟩
    have e1 : ∀ i j, bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y)
        (BvH d (fun y' => Y (t, y')) y i j) = ∑ c, f c * CH d (fun y' => Y (t, y')) y i j c := by
      intro i j
      rw [hpair]
      exact Finset.sum_congr rfl fun c _ => by rw [hf]
    have e2 : ∀ c, ∑ e, (gH d (fun y' => Y (t, y')) y)⁻¹ c e * muH d (fun y' => Y (t, y')) y c *
        fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e) = f c * muH d (fun y' => Y (t, y')) y c := by
      intro c
      rw [hf, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring
    simp only [e1, e2]
    have e3 : ∀ c, ∑ i, ∑ j, (gH d (fun y' => Y (t, y')) y)⁻¹ i j * (f c *
        CH d (fun y' => Y (t, y')) y i j c) =
        f c * ∑ i, ∑ j, (gH d (fun y' => Y (t, y')) y)⁻¹ i j * CH d (fun y' => Y (t, y')) y i j c := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e4 : ∑ i, ∑ j, (gH d (fun y' => Y (t, y')) y)⁻¹ i j *
        ∑ c, f c * CH d (fun y' => Y (t, y')) y i j c =
        ∑ c, ∑ i, ∑ j, (gH d (fun y' => Y (t, y')) y)⁻¹ i j * (f c *
        CH d (fun y' => Y (t, y')) y i j c) := by
      rw [← ve_sum3_cyc (fun i j c => (gH d (fun y' => Y (t, y')) y)⁻¹ i j * (f c *
        CH d (fun y' => Y (t, y')) y i j c))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    rw [e4, Finset.sum_congr rfl fun c _ => e3 c, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [muH, mul_neg, neg_neg]
  have hdet : ∑ i, ∑ j, ((gH d (fun y' => Y (t, y')) y).det * (gH d (fun y' => Y (t, y')) y)⁻¹ j i) *
      (-bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y i j) -
        bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y j i)) =
      (gH d (fun y' => Y (t, y')) y).det * ∑ i, ∑ j, (gH d (fun y' => Y (t, y')) y)⁻¹ j i *
      (-bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y i j) -
        bilH d (Y (t, y)) (velH d (fun y' => Y (t, y')) y) (BvH d (fun y' => Y (t, y')) y j i)) := by
    simp only [mul_assoc, ← Finset.mul_sum]
  rw [hdet, hS, hmu]
  have hs : Real.sqrt (gH d (fun y' => Y (t, y')) y).det * Real.sqrt (gH d (fun y' => Y (t, y')) y).det =
      (gH d (fun y' => Y (t, y')) y).det := Real.mul_self_sqrt hpos.le
  have hs0 : 0 < Real.sqrt (gH d (fun y' => Y (t, y')) y).det := Real.sqrt_pos.2 hpos
  unfold volH
  generalize Real.sqrt (gH d (fun y' => Y (t, y')) y).det = s at hs hs0 ⊢
  rw [← hs]
  field_simp

/-- **The divergence identity** `Σ_d ∂_d (vol g^{dc} μ_c) = vol · pot` (the definition of `potH`). -/
theorem sum_fderiv_fluxH {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hd : IsAK d Oa) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ Oa) (hx : x ∈ Ω) :
    ∑ e, fderiv ℝ (fluxH d X e) x (ebn e) = volH d X x * potH d X x := by
  have hvpos : 0 < volH d X x := by
    unfold volH
    exact Real.sqrt_pos.2 (iv_gH_posdef hd hX hXO hx).det_pos
  have hpot : potH d X x = (volH d X x)⁻¹ * ∑ c, fderiv ℝ (fluxH d X c) x (ebn c) := rfl
  rw [hpot, ← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul]

/-- **The first variation of the volume density, in divergence form**:
`∂ₜ √det g = -pot² √det g + Σ_d ∂_d (pot · vol g^{dc} μ_c)`. -/
theorem hasDerivAt_volH_div (hd : IsAK d Oa) (hF : IsLagFlowH d Oa Y O) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hq : (t, y) ∈ O) :
    HasDerivAt (fun s => volH d (fun y' => Y (s, y')) y)
      (-(potH d (fun y' => Y (t, y')) y) ^ 2 * volH d (fun y' => Y (t, y')) y +
        ∑ e, fderiv ℝ (fun y' => potH d (fun y' => Y (t, y')) y' *
          fluxH d (fun y' => Y (t, y')) e y') y (ebn e)) t := by
  have hLt := hF.isLagH t
  have hXO : ∀ x ∈ {y | (t, y) ∈ O}, (fun y' => Y (t, y')) x ∈ Oa := fun x hx => hF.mem _ hx
  have hP := iv_gH_posdef hd hLt hXO hq
  have hsym : ∀ a b, (gH d (fun y' => Y (t, y')) y)⁻¹ a b = (gH d (fun y' => Y (t, y')) y)⁻¹ b a :=
    fun a b => by simpa using (hP.inv.isHermitian.apply a b).symm
  refine (hasDerivAt_volH_slice hd hF hq).congr_deriv ?_
  have hpd : DifferentiableAt ℝ (potH d (fun y' => Y (t, y'))) y := iv_potH_diff hd hLt hXO hq
  have hfd : ∀ e, DifferentiableAt ℝ (fluxH d (fun y' => Y (t, y')) e) y := fun e =>
    iv_flux_diff hd hLt hXO hq e
  have hprod : ∀ e, fderiv ℝ (fun y' => potH d (fun y' => Y (t, y')) y' *
      fluxH d (fun y' => Y (t, y')) e y') y (ebn e) =
      potH d (fun y' => Y (t, y')) y * fderiv ℝ (fluxH d (fun y' => Y (t, y')) e) y (ebn e) +
        fluxH d (fun y' => Y (t, y')) e y * fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e) := by
    intro e
    rw [fderiv_fun_mul hpd (hfd e)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [hprod, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_fderiv_fluxH hd hLt hXO hq]
  have hsw : ∑ c, ∑ e, (gH d (fun y' => Y (t, y')) y)⁻¹ c e * muH d (fun y' => Y (t, y')) y c *
      fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e) =
      ∑ e, (∑ b, (gH d (fun y' => Y (t, y')) y)⁻¹ e b * muH d (fun y' => Y (t, y')) y b) *
        fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hsym e c]
  rw [hsw, Finset.mul_sum]
  have hfl : ∀ e, volH d (fun y' => Y (t, y')) y * ((∑ b, (gH d (fun y' => Y (t, y')) y)⁻¹ e b *
      muH d (fun y' => Y (t, y')) y b) * fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e)) =
      fluxH d (fun y' => Y (t, y')) e y * fderiv ℝ (potH d (fun y' => Y (t, y'))) y (ebn e) := by
    intro e; unfold fluxH; ring
  simp only [hfl]
  ring

end slice

/-- info: 'CWFlow.AK.ve_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ve_compat

/-- info: 'CWFlow.AK.hasDerivAt_gH_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_gH_slice

/-- info: 'CWFlow.AK.hasDerivAt_volH_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_volH_slice

/-- info: 'CWFlow.AK.sum_fderiv_fluxH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_fderiv_fluxH

/-- info: 'CWFlow.AK.hasDerivAt_volH_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_volH_div

end CWFlow.AK
