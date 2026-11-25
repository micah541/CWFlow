import CWFlow.Hairclip.NormalChartGeom

/-!
# WP-15: local normal coordinates and smoothness of the rescaled curve

* `normalCoords_local : normalCoords_local_statement` (`U1_regularity_v44.tex:123`, `:133`): `Ψ` has invertible
  derivative where `1 − k n ≠ 0` (`Geom.dPsiEquiv`), so by the inverse function theorem (`ContDiffAt.
  toOpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`) it has a `C^∞` local inverse on an open set of
  `ℂ`; `(X, N) = Ψ⁻¹ ∘ Γ`.
* `frameCurve_smooth : frameCurve_smooth_statement` (`U1_regularity_v44.tex:133`, "`G` is `C^∞`").
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace NormalChart

open CWFlow.Curve GraphOp

theorem contDiff_k (S : Shrinker) : ContDiff ℝ ∞ S.k := by
  have h : S.k = fun x => ⟪deriv S.T x, S.nu x⟫ := funext (Geom.k_eq S)
  rw [h]
  have h1 : ContDiff ℝ ∞ (deriv S.T) := (contDiff_infty_iff_deriv.mp S.contDiff_T).2
  exact h1.inner ℝ (Geom.contDiff_nu S)

theorem continuous_alG (S : Shrinker) : Continuous fun p : ℝ × ℝ => alG (S.k p.1) p.2 := by
  unfold alG
  exact continuous_const.sub (((contDiff_k S).continuous.comp continuous_fst).mul continuous_snd)

/-- **Local normal coordinates** (`U1_regularity_v44.tex:123`, `:133`). -/
theorem normalCoords_local : normalCoords_local_statement := by
  intro S Γ V q₀ x₀ n₀ hV hq₀ hΓ hΓq₀ hal
  have hf : ContDiffAt ℝ ∞ (Geom.PsiP S) (x₀, n₀) := (Geom.contDiff_PsiP S).contDiffAt
  have hf' : HasFDerivAt (Geom.PsiP S)
      ((Geom.dPsiEquiv S x₀ n₀ hal : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ) (x₀, n₀) := by
    rw [Geom.dPsiEquiv_coe]; exact Geom.hasFDerivAt_PsiP S x₀ n₀
  set e := hf.toOpenPartialHomeomorph (Geom.PsiP S) hf' (by simp) with he
  have he_coe : (e : ℝ × ℝ → ℂ) = Geom.PsiP S := rfl
  set T' : Set ℂ := e.target ∩ e.symm ⁻¹' {p | alG (S.k p.1) p.2 ≠ 0} with hT'
  have hT'o : IsOpen T' :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_ne_fun (continuous_alG S) continuous_const)
  have hsymm : ContDiffOn ℝ ∞ e.symm T' := by
    intro z hz
    have hz1 : z ∈ e.target := hz.1
    have hz2 : alG (S.k (e.symm z).1) (e.symm z).2 ≠ 0 := hz.2
    have hd : HasFDerivAt e ((Geom.dPsiEquiv S _ _ hz2 : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ) (e.symm z) := by
      rw [Geom.dPsiEquiv_coe, he_coe]; exact Geom.hasFDerivAt_PsiP S _ _
    have hc : ContDiffAt ℝ ∞ e (e.symm z) := by rw [he_coe]; exact (Geom.contDiff_PsiP S).contDiffAt
    exact (e.contDiffAt_symm hz1 hd hc).contDiffWithinAt
  set W : Set (ℝ × ℝ) := V ∩ Γ ⁻¹' T' with hW
  have hWo : IsOpen W := hΓ.continuousOn.isOpen_inter_preimage hV hT'o
  have hsrc : (x₀, n₀) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hinv : e.symm (Γ q₀) = (x₀, n₀) := by
    have h1 : Γ q₀ = e (x₀, n₀) := hΓq₀
    rw [h1, e.left_inv hsrc]
  have hq₀W : q₀ ∈ W := by
    refine ⟨hq₀, ?_, ?_⟩
    · have h1 : Γ q₀ = e (x₀, n₀) := hΓq₀
      rw [h1]; exact e.map_source hsrc
    · show alG (S.k (e.symm (Γ q₀)).1) (e.symm (Γ q₀)).2 ≠ 0
      rw [hinv]; exact hal
  have hG : ContDiffOn ℝ ∞ (fun q => e.symm (Γ q)) W :=
    hsymm.comp (hΓ.mono inter_subset_left) fun q hq => hq.2
  refine ⟨W, fun q => (e.symm (Γ q)).1, fun q => (e.symm (Γ q)).2, inter_subset_left, hq₀W,
    ⟨hWo, contDiff_fst.comp_contDiffOn hG, contDiff_snd.comp_contDiffOn hG, ?_⟩, by simp [hinv], by simp [hinv]⟩
  intro q hq
  have h := e.right_inv hq.2.1
  rw [he_coe] at h
  exact h.symm

/-- **The rescaled curve is `C^∞`** (`U1_regularity_v44.tex:133`). -/
theorem frameCurve_smooth : frameCurve_smooth_statement := by
  intro I γ hγ t lam xi O hO ht hlam hxi hlam0
  have hOI : IsOpen {τ | τ ∈ O ∧ t τ ∈ I} := ht.continuousOn.isOpen_inter_preimage hO hγ.isOpen
  refine ⟨hOI, ?_⟩
  set D : Set (ℝ × ℝ) := {τ | τ ∈ O ∧ t τ ∈ I} ×ˢ univ
  have hDO : ∀ q ∈ D, q.1 ∈ O := fun q hq => hq.1.1
  have hfst : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.1) D := contDiffOn_fst
  have ht' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => t q.1) D := ht.comp hfst hDO
  have hl' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => lam q.1) D := hlam.comp hfst hDO
  have hx' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => xi q.1) D := hxi.comp hfst hDO
  have hpair : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((t q.1, q.2) : ℝ × ℝ)) D := ht'.prodMk contDiffOn_snd
  have hg : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ (t q.1, q.2)) D :=
    hγ.smooth.comp hpair fun q hq => ⟨hq.1.2, mem_univ _⟩
  have hc : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f D → ContDiffOn ℝ ∞ (fun q => ((f q : ℝ) : ℂ)) D :=
    fun hf => Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hnum : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ (t q.1, q.2) - (xi q.1 : ℂ)) D := hg.sub (hc hx')
  have hli : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (lam q.1)⁻¹) D := hl'.inv fun q hq => hlam0 _ (hDO q hq)
  refine (hnum.mul (hc hli)).congr fun q _ => ?_
  simp only [frameCurve, div_eq_mul_inv, Complex.ofReal_inv]

end NormalChart

end CWFlow.Hairclip
