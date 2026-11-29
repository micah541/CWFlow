import CWFlow.Hairclip.K5JoinCalc
import CWFlow.Hairclip.EI.SupsCalc

/-!
# WP-19: `x`-jets of a function that is `C^∞` on an open set of `ℝ × ℝ`, and their `τ`-derivatives

Generic calculus for U-1 (a) (`v44/U1_regularity_v44.tex:178`: "the chain rule gives continuity of `∂ₓᵏu` and of
`∂_τ∂ₓᵏu = …`, which equals `∂ₓᵏ∂_τu`"). Records `writeup/lean_wp/WP19/`.

For `F` `C^∞` on an open `Ω ⊆ ℝ × ℝ`: `px F = DF(·)(0, 1)`, `pt F = DF(·)(1, 0)`, `pxk k F = px^k F`.
* `pxk_smooth`: `pxk k F` is `C^∞` on `Ω`;
* `iteratedDeriv_slice`: `∂ₓᵏ F(τ, ·)` at `x` is `pxk k F (τ, x)`;
* `pt_pxk`: `pt (pxk k F) = pxk k (pt F)` on `Ω` (Schwarz, by induction);
* `hasDerivAt_t_pxk`: `∂_τ (pxk k F)(·, x) = pxk k (pt F)`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

/-- `∂ₓ F = DF(·)(0, 1)`. -/
def px (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)

/-- `∂_τ F = DF(·)(1, 0)`. -/
def pt (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (1, 0)

/-- `∂ₓᵏ F`. -/
def pxk : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, F => F
  | k + 1, F => px (pxk k F)

@[simp] theorem pxk_zero (F : ℝ × ℝ → ℝ) : pxk 0 F = F := rfl

theorem pxk_succ (k : ℕ) (F : ℝ × ℝ → ℝ) : pxk (k + 1) F = px (pxk k F) := rfl

variable {Ω : Set (ℝ × ℝ)}

theorem fderiv_smooth (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiffOn ℝ ∞ (fderiv ℝ F) Ω :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hF).2

theorem px_smooth (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiffOn ℝ ∞ (px F) Ω :=
  (fderiv_smooth hΩ hF).clm_apply contDiffOn_const

theorem pt_smooth (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiffOn ℝ ∞ (pt F) Ω :=
  (fderiv_smooth hΩ hF).clm_apply contDiffOn_const

theorem pxk_smooth (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (pxk k F) Ω
  | 0 => hF
  | k + 1 => px_smooth hΩ (pxk_smooth hΩ hF k)

theorem hasDerivAt_px_slice (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) {τ x : ℝ}
    (hq : (τ, x) ∈ Ω) : HasDerivAt (fun y => F (τ, y)) (px F (τ, x)) x :=
  K5.hasDerivAt_x hF hΩ hq

theorem hasDerivAt_pt_slice (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) {τ x : ℝ}
    (hq : (τ, x) ∈ Ω) : HasDerivAt (fun s => F (s, x)) (pt F (τ, x)) τ :=
  K5.hasDerivAt_t hF hΩ hq

/-- Schwarz for one `x`- and one `τ`-derivative. -/
theorem pt_px (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) {q : ℝ × ℝ} (hq : q ∈ Ω) :
    pt (px F) q = px (pt F) q := by
  have h1 := (K5.hasFDerivAt_fderiv_apply hF hΩ hq ((0, 1) : ℝ × ℝ)).fderiv
  have h2 := (K5.hasFDerivAt_fderiv_apply hF hΩ hq ((1, 0) : ℝ × ℝ)).fderiv
  have e1 : pt (px F) q = fderiv ℝ (fderiv ℝ F) q (1, 0) (0, 1) := by
    show fderiv ℝ (fun p => fderiv ℝ F p (0, 1)) q (1, 0) = _
    rw [h1]; rfl
  have e2 : px (pt F) q = fderiv ℝ (fderiv ℝ F) q (0, 1) (1, 0) := by
    show fderiv ℝ (fun p => fderiv ℝ F p (1, 0)) q (0, 1) = _
    rw [h2]; rfl
  rw [e1, e2, K5.fderiv2_symm hF hΩ hq]

theorem pt_pxk (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ∀ k : ℕ, ∀ q ∈ Ω, pt (pxk k F) q = pxk k (pt F) q
  | 0 => fun _ _ => rfl
  | k + 1 => fun q hq => by
    rw [pxk_succ, pt_px hΩ (pxk_smooth hΩ hF k) hq, pxk_succ]
    have hev : pt (pxk k F) =ᶠ[𝓝 q] pxk k (pt F) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hq) fun p hp => pt_pxk hΩ hF k p hp
    show fderiv ℝ (pt (pxk k F)) q (0, 1) = fderiv ℝ (pxk k (pt F)) q (0, 1)
    rw [hev.fderiv_eq]

theorem iteratedDeriv_slice (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ∀ k : ℕ, ∀ τ x : ℝ, (τ, x) ∈ Ω → iteratedDeriv k (fun y => F (τ, y)) x = pxk k F (τ, x)
  | 0 => fun _ _ _ => by simp
  | k + 1 => fun τ x hq => by
    rw [iteratedDeriv_succ]
    have hO : IsOpen {y : ℝ | (τ, y) ∈ Ω} := hΩ.preimage (continuous_const.prodMk continuous_id)
    have hev : iteratedDeriv k (fun y => F (τ, y)) =ᶠ[𝓝 x] fun y => pxk k F (τ, y) :=
      Filter.eventuallyEq_of_mem (hO.mem_nhds hq) fun y hy => iteratedDeriv_slice hΩ hF k τ y hy
    rw [hev.deriv_eq, (hasDerivAt_px_slice hΩ (pxk_smooth hΩ hF k) hq).deriv, pxk_succ]

theorem hasDerivAt_t_pxk (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) (k : ℕ) {τ x : ℝ}
    (hq : (τ, x) ∈ Ω) : HasDerivAt (fun s => pxk k F (s, x)) (pxk k (pt F) (τ, x)) τ := by
  rw [← pt_pxk hΩ hF k _ hq]
  exact hasDerivAt_pt_slice hΩ (pxk_smooth hΩ hF k) hq

theorem contDiffAt_slice (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) {τ x : ℝ}
    (hq : (τ, x) ∈ Ω) : ContDiffAt ℝ ∞ (fun y => F (τ, y)) x :=
  (hF.contDiffAt (hΩ.mem_nhds hq)).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem continuousOn_pxk (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) (k : ℕ) :
    ContinuousOn (pxk k F) Ω :=
  (pxk_smooth hΩ hF k).continuousOn

/-! ### Odd derivatives of a function even near `0` -/

theorem iteratedDeriv_odd_zero {f : ℝ → ℝ} (he : ∀ᶠ y in 𝓝 (0 : ℝ), f (-y) = f y) {k : ℕ} (hk : Odd k) :
    iteratedDeriv k f 0 = 0 := by
  have h1 : iteratedDeriv k (fun y => f (-y)) 0 = (-1 : ℝ) ^ k • iteratedDeriv k f (-0) :=
    iteratedDeriv_comp_neg k f 0
  have h2 : iteratedDeriv k (fun y => f (-y)) 0 = iteratedDeriv k f 0 :=
    (Filter.EventuallyEq.iteratedDeriv_eq k he)
  rw [h2, neg_zero, hk.neg_one_pow, smul_eq_mul] at h1
  linarith

end CWFlow.Hairclip.U1P
