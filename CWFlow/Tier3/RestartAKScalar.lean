import CWFlow.Tier3.GraphFamilyAKU
import CWFlow.AK.NormalFlowAK
import CWFlow.AK.WeinsteinAK
import CWFlow.Flow.RestartScalar

/-!
# Restarting a flow in an almost Kähler manifold: the scalar side (tier 3, P14m)

`rsa_scalar`: the almost Kähler version of `rst_scalar` (`Flow/Restart.lean`). If `w` is jointly smooth on `[0, δ] × M`
with `w₀ = 0`, and `D`, `Ψ` are Weinstein data for `F`, then for some `s ∈ (0, δ]` and `T₁ > s` there is a flow
`Θ` on `[0, T₁]` starting from the graph `graphMapAK D Ψ (w s)`.

The scalar data `w_s` tend to the datum `0` as `s → 0⁺` (`Bridge.tendsto_scalarFam_zero`, which depends only on the
metric); continuous dependence for the Mantegazza–Martinazzi equation (`ShortTime.mantegazza_martinazzi`, generic over
the equation data `OpBridge.opData g (isChartOp_akOp hD)`) gives a solution from the datum `w_s` on a time interval
`[0, T₁]` independent of small `s`. Its graph family (`isNormalFamilyAK_graphFamU`, a copy of `GraphFamily` for an
arbitrary datum) is a normal family, and Claim 3.3 (`exists_flowAK_of_normal_family`) makes it a flow.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open scoped ContDiff Matrix Topology Manifold

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- **Restart on the scalar side.** -/
theorem rsa_scalar (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) {A : AKMfd ι N} {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ)
    {δ : ℝ} (hδ : 0 < δ) {w : ℝ → M → ℝ}
    (hwsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => w q.1 q.2) (Icc 0 δ ×ˢ univ))
    (hw0 : ∀ x, w 0 x = 0) :
    ∃ T₁ s : ℝ, 0 < s ∧ s ≤ δ ∧ s < T₁ ∧ ∃ Θ : ℝ → M → N, IsFlowAK (n := n) A T₁ Θ ∧
      Θ 0 = graphMapAK D Ψ (w s) := by
  obtain ⟨T₁, hT₁, u0, hu0⟩ := exists_akOp_solution g hD
  have hseq0 : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hpos : ∀ k : ℕ, 0 < δ / ((k : ℝ) + 2) := fun k => by positivity
  have hseq : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hseq0, Eventually.of_forall hpos⟩
  have hle : ∀ k : ℕ, δ / ((k : ℝ) + 2) ≤ δ := fun k => by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hconv : ∀ j : ℕ, ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ x : M,
      fiberNorm g 0 (0 + j) x ((iteratedCovGrad g 0 0 j
        (Bridge.scalarFam g w (δ / ((k : ℝ) + 2)) - (0 : SmoothCcTensor g 0 0))).toSection x) ≤ ε := by
    intro j ε hε
    have h := Bridge.tendsto_scalarFam_zero g hδ hwsm hw0 j ε hε
    filter_upwards [hseq.eventually h] with k hk
    simpa only [sub_zero] using hk
  obtain ⟨wv, hev, -⟩ := (ShortTime.mantegazza_martinazzi (OpBridge.opData g (isChartOp_akOp hD))
    (by norm_num) g).2.2 0 T₁ u0 hu0 (fun k : ℕ => Bridge.scalarFam g w (δ / ((k : ℝ) + 2))) hconv
  obtain ⟨k, hk1, hk2⟩ := (hev.and (hseq0.eventually (gt_mem_nhds hT₁))).exists
  have hs0 := hpos k
  have hsδ := hle k
  have hsl : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ (w (δ / ((k : ℝ) + 2))) :=
    Bridge.contMDiff_slice_fn hwsm ⟨hs0.le, hsδ⟩
  obtain ⟨χ, hχ0, hflow⟩ := exists_flowAK_of_normal_family hA hk1.pos
    (isNormalFamilyAK_graphFamU g hD hk1 hdim hA hΨ)
  refine ⟨T₁, δ / ((k : ℝ) + 2), hs0, hsδ, hk2, _, hflow, ?_⟩
  funext x
  show graphFamAK D Ψ g (wv k) 0 (χ 0 x) = _
  rw [hχ0, graphFamAK_zeroU g hD hk1, Bridge.fnOf_scalarFam g hsl]

/-- info: 'CWFlow.AK.rsa_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rsa_scalar

end CWFlow.AK
