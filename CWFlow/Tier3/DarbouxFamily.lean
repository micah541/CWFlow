import CWFlow.AK.MoserAK
import CWFlow.Moser.Param
import CWFlow.Tier3.RadialPoint
import CWFlow.Tier3.MoserDeriv

/-!
# A smooth family of Darboux charts of uniform radius in one chart of `N` (tier 3, blueprint P13b)

Setting: `O ⊆ 𝕍 = EuclideanSpace ℝ ι` open, `d : AKData ι` with `IsAK d O`; `𝒬 = 𝔼 × 𝔼*` with
`𝔼 = EuclideanSpace ℝ (Fin n)` the model of the Darboux ball, `ω_can = omCanForm`
(`omCanForm ![a, b] = omegaCanVal a b = a₂ b₁ − b₂ a₁`, as in `AK/MoserAK.lean`).  Parameters are
`π = (y, v) ∈ 𝒫 = 𝕍 × (𝒬 →L[ℝ] 𝕍)` and `Ups π q = y + v q` is the affine chart.

For `π` in a compact set `K` of parameters with `y ∈ O` and `v` linear symplectic at `y`
(`bilW (d.om y) (v a) (v b) = omegaCanVal a b`), `exists_darbouxFamily` produces, for a uniform radius `ρ > 0`,
maps `Υ π = Ups π ∘ φ_π` on `ball 0 ρ` with `Υ π 0 = y`, `DΥ π 0 = v`, values in `O`, and
`Υ π ^* ω = ω_can` (`pullback2 (omForm d) (Υ π) q = omCanForm`), jointly smooth in `(π, q)` on an open set
containing `K ×ˢ ball 0 ρ`.

Construction: `ω'_π = Ups π ^* ω` (closed, equal to `ω_can` at `0` for `π ∈ K`), `σ_π = ω'_π − ω_can`,
`β_π = radialPrimP σ_π` for the full dilation (`Tier3/RadialPoint.lean`), then parametric Moser
(`Moser/Param.lean`) with `λ = λ_can` gives `φ_π`, `φ_π ^* ω' = ω_can`; `Dφ_π(0) = id` is
`Tier3/MoserDeriv.lean`.  The universe of `ι` is `Type` because the parametric integral lemma of `ShortTime` puts
the parameter space and the target in one universe.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Family

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

/-- The affine chart `q ↦ y + v q` of the parameter `π = (y, v)`. -/
def Ups (π : 𝒫) (q : 𝒬) : 𝕍 := π.1 + π.2 q

/-- `ω'_π = Ups π ^* ω`. -/
def omP (d : AKData ι) (π : 𝒫) (q : 𝒬) : 𝒬 [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback2 (omForm d) (Ups π) q

/-- `σ_π = ω'_π − ω_can`. -/
def sigP (d : AKData ι) (π : 𝒫) : 𝒬 → 𝒬 [⋀^Fin 2]→L[ℝ] ℝ :=
  omP d π + fun _ => (-1 : ℝ) • omCanForm (E := 𝔼)

theorem contDiffOn_smul_alt {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X → ℝ} {g : X → W [⋀^Fin 2]→L[ℝ] ℝ} {s : Set X}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun x => f x • g x) s :=
  hf.smul hg

theorem contDiff_Ups : ContDiff ℝ ∞ (fun z : 𝒫 × 𝒬 => Ups z.1 z.2) :=
  (contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd)

theorem contDiff_Ups_slice (π : 𝒫) : ContDiff ℝ ∞ (Ups π) :=
  (contDiff_Ups (n := n) (ι := ι)).comp (contDiff_const.prodMk contDiff_id)

theorem hasFDerivAt_Ups (π : 𝒫) (q : 𝒬) : HasFDerivAt (Ups π) π.2 q :=
  π.2.hasFDerivAt.const_add π.1

theorem Ups_zero (π : 𝒫) : Ups π 0 = π.1 := by simp [Ups]

theorem omP_eq (d : AKData ι) (π : 𝒫) (q : 𝒬) :
    omP d π q = ∑ k, ∑ l, (d.om (Ups π q) k l / 2) •
      wedge1 ((EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ).comp π.2)
        ((EuclideanSpace.proj (𝕜 := ℝ) l : 𝕍 →L[ℝ] ℝ).comp π.2) := by
  rw [omP, pullback2_omForm, (hasFDerivAt_Ups π q).fderiv]

theorem contDiffOn_omP {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {U : Set (𝒫 × 𝒬)}
    (hU : ∀ z ∈ U, Ups z.1 z.2 ∈ O) :
    ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => omP d z.1 z.2) U := by
  have hP : ∀ k : ι, ContDiffOn ℝ ∞
      (fun z : 𝒫 × 𝒬 => (EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ).comp z.1.2) U :=
    fun k => (contDiffOn_const (c := (EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ))).clm_comp
      (contDiff_snd.comp contDiff_fst).contDiffOn
  have h : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => ∑ k, ∑ l, (d.om (Ups z.1 z.2) k l / 2) •
      wedge1 ((EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ).comp z.1.2)
        ((EuclideanSpace.proj (𝕜 := ℝ) l : 𝕍 →L[ℝ] ℝ).comp z.1.2)) U :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => by
      have hs : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => d.om (Ups z.1 z.2) k l / 2) U :=
        (((hd.smooth_om k l).comp (contDiff_Ups (n := n) (ι := ι)).contDiffOn hU).div_const 2)
      have hw : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 =>
          wedge1 ((EuclideanSpace.proj (𝕜 := ℝ) k : 𝕍 →L[ℝ] ℝ).comp z.1.2)
            ((EuclideanSpace.proj (𝕜 := ℝ) l : 𝕍 →L[ℝ] ℝ).comp z.1.2)) U :=
        contDiffOn_wedge1 (hP k) (hP l)
      exact contDiffOn_smul_alt hs hw
  exact h.congr fun z _ => omP_eq d z.1 z.2

theorem contDiffOn_sigP {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {U : Set (𝒫 × 𝒬)}
    (hU : ∀ z ∈ U, Ups z.1 z.2 ∈ O) :
    ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => sigP d z.1 z.2) U :=
  (contDiffOn_omP hd hU).add contDiffOn_const

theorem sigP_apply (d : AKData ι) (π : 𝒫) (q a b : 𝒬) :
    sigP d π q ![a, b] = omP d π q ![a, b] - omegaCanVal a b := by
  show (omP d π q + (-1 : ℝ) • omCanForm (E := 𝔼)) ![a, b] = _
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, omCanForm_apply,
    smul_eq_mul]
  ring

theorem omP_apply (d : AKData ι) (π : 𝒫) (q a b : 𝒬) :
    omP d π q ![a, b] = omForm d (Ups π q) ![π.2 a, π.2 b] := by
  rw [omP, pullback2_apply, (hasFDerivAt_Ups π q).fderiv]

/-- `ω'_π` is closed where the chart lands in `O`. -/
theorem extDeriv_omP {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) (π : 𝒫) {q : 𝒬}
    (hq : Ups π q ∈ O) : extDeriv (omP d π) q = 0 := by
  have hG : ContDiffAt ℝ ∞ (Ups π) q := (contDiff_Ups_slice π).contDiffAt
  have hω : DifferentiableAt ℝ (omForm d) (Ups π q) :=
    differentiableAt_omForm hd.isOpen hd.smooth_om hq
  have hfun : omP d π = fun x =>
      (omForm d (Ups π x)).compContinuousLinearMap (fderiv ℝ (Ups π) x) := rfl
  rw [hfun, extDeriv_pullback (r := ∞) hω hG
      (by rw [minSmoothness_of_isRCLikeNormedField, ← one_add_one_eq_two]; exact iv_one_add_one_le),
    extDeriv_omForm hd _ hq]
  ext v
  simp

theorem contDiffOn_omP_slice {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) (π : 𝒫) :
    ContDiffOn ℝ ∞ (omP d π) {q : 𝒬 | Ups π q ∈ O} := by
  have h := contDiffOn_omP hd (U := {z : 𝒫 × 𝒬 | Ups z.1 z.2 ∈ O}) (fun z hz => hz)
  have hc : ContDiff ℝ ∞ (fun q : 𝒬 => ((π, q) : 𝒫 × 𝒬)) := contDiff_const.prodMk contDiff_id
  have h2 := h.comp hc.contDiffOn (t := {z : 𝒫 × 𝒬 | Ups z.1 z.2 ∈ O}) (s := {q : 𝒬 | Ups π q ∈ O})
    (fun q hq => hq)
  exact h2

theorem isOpen_Ups_preimage {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) (π : 𝒫) :
    IsOpen {q : 𝒬 | Ups π q ∈ O} :=
  hd.isOpen.preimage (contDiff_Ups_slice π).continuous

theorem extDeriv_sigP {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) (π : 𝒫) {q : 𝒬}
    (hq : Ups π q ∈ O) : extDeriv (sigP d π) q = 0 := by
  have hdiff : DifferentiableAt ℝ (omP d π) q :=
    ((contDiffOn_omP_slice hd π).contDiffAt ((isOpen_Ups_preimage hd π).mem_nhds hq)).differentiableAt
      (by simp)
  show extDeriv (omP d π + fun _ => (-1 : ℝ) • omCanForm (E := 𝔼)) q = 0
  rw [extDeriv_add hdiff (differentiableAt_const _), extDeriv_omP hd π hq,
    extDeriv_const_form, add_zero]

end Family

end CWFlow.AK
