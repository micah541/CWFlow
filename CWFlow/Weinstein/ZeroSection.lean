import CWFlow.Moser.Field

/-!
# The Weinstein primitive near the zero section

For the concrete primitive `β = beta J F A` (`Weinstein/Coord.lean`):

* `contDiffAt_beta`: `β` is smooth where `F` and `A` are;
* `extDeriv_beta_zero`: `dβ = Φ₀*ω₀ − ω_can` vanishes on the zero section;
* `iotaT_beta_invertible`: hence `ι_· Ω_t` is invertible at `(x, 0)` for every `t`, with `Ω_t = ω_can + t·dβ`,
  and so (by `eventually_iotaT_invertible`, `contDiffAt_moserField`) the Moser field is defined and smooth
  near `(t, (x, 0))`;
* `moserField_zero`: the Moser field vanishes on the zero section (since `β = 0` there).
-/

open ContinuousAlternatingMap Filter

open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff

noncomputable section

namespace CWFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : V →L[ℝ] V} {F : E → V} {A : E → E →L[ℝ] V}

theorem contDiffAt_pb1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : W → V} {p : W}
    (hΦ : ContDiffAt ℝ ∞ Φ p) : ContDiffAt ℝ ∞ (pb1 J Φ) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q => lam0L J (Φ q)) p := (lam0L J).contDiff.contDiffAt.comp p hΦ
  exact h1.clm_comp (hΦ.fderiv_right (m := ∞) le_rfl)

theorem contDiffAt_beta {x ξ : E} (hF : ContDiffAt ℝ ∞ F x) (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (beta J F A) (x, ξ) := by
  set p : E × E := (x, ξ)
  have hFst : ContDiffAt ℝ ∞ (fun q : E × E => F q.1) p := hF.comp p contDiffAt_fst
  have hlift : ContDiffAt ℝ ∞ (fun q : E × E => A q.1 q.2) p :=
    (hA.comp p contDiffAt_fst).clm_apply contDiffAt_snd
  have hPhi : ContDiffAt ℝ ∞ (Phi0 J F A) p := hFst.sub (J.contDiff.contDiffAt.comp p hlift)
  have hell : ContDiffAt ℝ ∞ (ell F A) p := contDiffAt_const.mul (hFst.inner ℝ hlift)
  have hlam : ContDiffAt ℝ ∞ (lamCan (E := E)) p := by
    have hL : (lamCan : E × E → E × E →L[ℝ] ℝ) =
        fun q => (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip
          (ContinuousLinearMap.fst ℝ E E)).comp
          ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ E E))) q := by
      funext q
      rfl
    rw [hL]
    exact ContinuousLinearMap.contDiff _ |>.contDiffAt
  exact (((contDiffAt_pb1 hPhi).sub hlam).sub (contDiffAt_pb1 hFst)).sub
    (hell.fderiv_right (m := ∞) le_rfl)

/-- `dβ = 0` on the zero section. -/
theorem extDeriv_beta_zero (hJi : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (hJJ : ∀ v, J (J v) = -v) {x : E}
    (hF : ContDiffAt ℝ ∞ F x) (hA : ContDiffAt ℝ ∞ A x)
    (hL : ∀ u w, ⟪J (fderiv ℝ F x u), fderiv ℝ F x w⟫ = 0)
    (hA1 : ∀ ξ u, ⟪A x ξ, fderiv ℝ F x u⟫ = ⟪ξ, u⟫) (hA2 : ∀ ξ η, ⟪J (A x ξ), A x η⟫ = 0) :
    extDeriv (toAlt1 (beta J F A)) (x, 0) = 0 := by
  have hb := (contDiffAt_beta (J := J) (ξ := (0 : E)) hF hA).differentiableAt (by simp)
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, extDeriv_toAlt1 hb,
    dOne_beta hJi hJJ (hF.of_le (WithTop.coe_le_coe.2 le_top)) (hA.of_le (WithTop.coe_le_coe.2 le_top)) hL,
    pb2_Phi0_zero hJi hJJ (hF.differentiableAt (by simp)) (hA.differentiableAt (by simp)) hL hA1 hA2]
  simp

/-- At the zero section, `ι_· Ω_t` is invertible for every `t`. -/
theorem iotaT_beta_invertible (hJi : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (hJJ : ∀ v, J (J v) = -v) {x : E}
    (hF : ContDiffAt ℝ ∞ F x) (hA : ContDiffAt ℝ ∞ A x)
    (hL : ∀ u w, ⟪J (fderiv ℝ F x u), fderiv ℝ F x w⟫ = 0)
    (hA1 : ∀ ξ u, ⟪A x ξ, fderiv ℝ F x u⟫ = ⟪ξ, u⟫) (hA2 : ∀ ξ η, ⟪J (A x ξ), A x η⟫ = 0) (t : ℝ) :
    ∃ e : (E × E) ≃L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ),
      (e : _ →L[ℝ] _) = iotaT (omegaCan (E := E)) (beta J F A) t (x, 0) :=
  iotaT_invertible_of_extDeriv_zero (e₀ := omegaCanEquiv) coe_omegaCanEquiv t
    (extDeriv_beta_zero hJi hJJ hF hA hL hA1 hA2)

/-- The Moser field vanishes on the zero section. -/
theorem moserField_zero (hJi : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) {x : E} (hF : DifferentiableAt ℝ F x)
    (hA : DifferentiableAt ℝ A x) (t : ℝ) :
    moserField (omegaCan (E := E)) (beta J F A) t (x, 0) = 0 := by
  have h0 : toAlt1 (beta J F A) (x, 0) = 0 := by
    ext v
    simp [beta_zero hJi hF hA]
  rw [moserField, h0, _root_.map_zero, neg_zero]

end CWFlow
