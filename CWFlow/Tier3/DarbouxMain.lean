import CWFlow.Tier3.DarbouxFamily
import CWFlow.Tier3.DarbouxParam

/-!
# The uniform Darboux family (tier 3, blueprint P13b): the main theorem

See `Tier3/DarbouxFamily.lean` for the setting and the construction.  `pullback2_moserEnd` is the fibrewise Moser
identity `(Ups π ∘ φ_π)^* ω = ω_can`; `exists_darbouxFamily` assembles the family with a uniform radius.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

/-- **Fibrewise Moser identity.**  On the fibre `Uf` (open, star-shaped about `0`, mapped by `Ups π` into `O`) with
`σ_π` smooth, `(Ups π ∘ moserEnd)^* ω = ω_can` at each starting point of a Moser curve. -/
theorem pullback2_moserEnd {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) (π : 𝒫) {Uf : Set 𝒬}
    (hUf : IsOpen Uf) (hUO : ∀ q ∈ Uf, Ups π q ∈ O)
    (hstar : ∀ q ∈ Uf, ∀ s ∈ Icc (0 : ℝ) 1, s • q ∈ Uf) (hσ : ContDiffOn ℝ ∞ (sigP d π) Uf) {q : 𝒬}
    (hq : q ∈ CWFlow.moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π)) Uf) :
    pullback2 (omForm d) (fun q => Ups π (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) Uf q)) q = omCanForm (E := 𝔼) := by
  have hβ := CWFlow.contDiffOn_radialPrimP hUf hstar hσ
  have hlam : ContDiffOn ℝ ∞ (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) Uf := contDiff_lamCan.contDiffOn
  have hcl : ∀ q ∈ Uf, extDeriv (sigP d π) q = 0 := fun q hq => extDeriv_sigP hd π (hUO q hq)
  have hdOne : ∀ {q : 𝒬}, q ∈ Uf → ∀ a b, CWFlow.dOne (CWFlow.radialPrimP (sigP d π)) q a b =
      sigP d π q ![a, b] := fun {q} hq => CWFlow.dOne_radialPrimP hUf hstar hσ hcl hq
  have hφd : DifferentiableAt ℝ (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) Uf) q :=
    ((CWFlow.contDiffOn_moserEnd hUf hlam hβ).contDiffAt
      ((CWFlow.isOpen_moserDom hUf hlam hβ).mem_nhds hq)).differentiableAt (by simp)
  have hmem : CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π)) Uf q ∈ Uf :=
    CWFlow.moserEnd_mem hUf hlam hβ hq
  have hT : DifferentiableAt ℝ (Ups π) (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) Uf q) := (hasFDerivAt_Ups π _).differentiableAt
  have hβd : DifferentiableAt ℝ (CWFlow.radialPrimP (sigP d π)) (CWFlow.moserEnd
      (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π)) Uf q) :=
    (hβ.contDiffAt (hUf.mem_nhds hmem)).differentiableAt (by simp)
  have key := pullback2_comp (omForm d) hφd hT
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  have e : (fun q => Ups π (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) Uf q)) = Ups π ∘ CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) Uf := rfl
  rw [e, key, pullback2_apply, omCanForm_apply]
  have hsymp := CWFlow.moserEnd_symplectic hUf hlam hβ hq (v 0) (v 1)
  rw [CWFlow.extDeriv_lamCan] at hsymp
  simp only [CWFlow.omegaT, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    one_smul] at hsymp
  rw [CWFlow.extDeriv_lamCan, CWFlow.extDeriv_toAlt1 hβd, hdOne hmem] at hsymp
  have h1 := sigP_apply d π (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
    (CWFlow.radialPrimP (sigP d π)) Uf q) (fderiv ℝ (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) Uf) q (v 0)) (fderiv ℝ (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) Uf) q (v 1))
  show omP d π _ ![_, _] = _
  linarith

/-- The set of `(π, z)` with `z` the start of a Moser curve of the fibre `π`. -/
def DomSet (d : AKData ι) (U : Set (𝒫 × 𝒬)) : Set (𝒫 × 𝒬) :=
  {z : 𝒫 × 𝒬 | z.2 ∈ CWFlow.moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
    (CWFlow.radialPrimP (sigP d z.1)) (Prod.mk z.1 ⁻¹' U)}

theorem mem_DomSet {d : AKData ι} {U : Set (𝒫 × 𝒬)} {π : 𝒫} {q : 𝒬} :
    (π, q) ∈ DomSet d U ↔ q ∈ CWFlow.moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U) := Iff.rfl

theorem contDiffOn_sigP_slice {d : AKData ι} {U : Set (𝒫 × 𝒬)}
    (h : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => sigP d z.1 z.2) U) (π : 𝒫) :
    ContDiffOn ℝ ∞ (sigP d π) (Prod.mk π ⁻¹' U) := by
  have hc : ContDiff ℝ ∞ (fun q : 𝒬 => ((π, q) : 𝒫 × 𝒬)) := contDiff_const.prodMk contDiff_id
  have h2 := h.comp hc.contDiffOn (t := U) (s := Prod.mk π ⁻¹' U) (fun q hq => Set.mem_preimage.mp hq)
  exact h2.congr fun q _ => rfl

/-- **The uniform family of Darboux charts** (blueprint Prop. `prop:unif`(b), local part).  `K` is a compact set of
parameters `π = (y, v)` with `y ∈ O` and `v` linear symplectic at `y`.  There are a radius `ρ > 0`, an open set
`U ⊇ K × ball 0 ρ` and a map `Υ`, smooth in `(π, q)` on `U`, with `Υ π 0 = y`, `DΥ π (0) = v`, values in `O`, and
`Υ π ^* ω = ω_can` on `ball 0 ρ`, for every `π ∈ K`. -/
theorem exists_darbouxFamily {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {K : Set 𝒫} (hK : IsCompact K)
    (hKO : ∀ π ∈ K, π.1 ∈ O)
    (hKs : ∀ π ∈ K, ∀ a b : 𝒬, bilW (d.om π.1) (π.2 a) (π.2 b) = omegaCanVal a b) :
    ∃ ρ > 0, ∃ U : Set (𝒫 × 𝒬), IsOpen U ∧ K ×ˢ Metric.ball (0 : 𝒬) ρ ⊆ U ∧
      ∃ Υ : 𝒫 → 𝒬 → 𝕍, ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => Υ z.1 z.2) U ∧
        (∀ π ∈ K, Υ π 0 = π.1 ∧ fderiv ℝ (Υ π) 0 = π.2) ∧
        (∀ π ∈ K, ∀ q ∈ Metric.ball (0 : 𝒬) ρ, Υ π q ∈ O) ∧
        ∀ π ∈ K, ∀ q ∈ Metric.ball (0 : 𝒬) ρ,
          pullback2 (omForm d) (Υ π) q = omCanForm (E := 𝔼) := by
  -- Step 1: a neighbourhood of `K` and a radius on which the affine charts land in `O`
  have hopen : IsOpen {z : 𝒫 × 𝒬 | Ups z.1 z.2 ∈ O} :=
    hd.isOpen.preimage (contDiff_Ups (n := n) (ι := ι)).continuous
  have hsub : K ×ˢ ({0} : Set 𝒬) ⊆ {z : 𝒫 × 𝒬 | Ups z.1 z.2 ∈ O} := by
    rintro ⟨π, q⟩ ⟨hπ, hq⟩
    rw [mem_singleton_iff] at hq
    subst hq
    show Ups π 0 ∈ O
    rw [Ups_zero]
    exact hKO π hπ
  obtain ⟨u, v, hu, hv, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton hopen hsub
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v (mem_singleton _))
  have hmap : ∀ π ∈ u, ∀ q ∈ Metric.ball (0 : 𝒬) r₀, Ups π q ∈ O := fun π hπ q hq =>
    huv (mk_mem_prod hπ (hball hq))
  -- Step 2: the parameter-dependent domain and the data of the parametric Moser theorem
  set U0 : Set (𝒫 × 𝒬) := u ×ˢ Metric.ball (0 : 𝒬) r₀ with hU0def
  have hU0 : IsOpen U0 := hu.prod Metric.isOpen_ball
  have hUO : ∀ z ∈ U0, Ups z.1 z.2 ∈ O := fun z hz => hmap z.1 hz.1 z.2 hz.2
  have hstar : ∀ z ∈ U0, ∀ s ∈ Icc (0 : ℝ) 1, (z.1, s • z.2) ∈ U0 := by
    intro z hz s hs
    refine ⟨hz.1, ?_⟩
    have h2 := hz.2
    rw [mem_ball_zero_iff] at h2 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖z.2‖ ≤ 1 * ‖z.2‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖z.2‖ := one_mul _
      _ < r₀ := h2
  have hσJ : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => sigP d z.1 z.2) U0 := contDiffOn_sigP hd hUO
  have hβJ : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 =>
      (fun π : 𝒫 => CWFlow.radialPrimP (sigP d π)) z.1 z.2) U0 :=
    CWFlow.contDiffOn_radialPrimP_param (σ := fun π => sigP d π) hU0 hstar hσJ
  obtain ⟨hDopen, hEnd⟩ := moserParam (β := fun π : 𝒫 => CWFlow.radialPrimP (sigP d π)) hU0 hβJ
  have hDopen' : IsOpen (DomSet d U0) := hDopen
  -- Step 3: facts at the parameters of `K`
  have key : ∀ π ∈ K, π ∈ u ∧ (0 : 𝒬) ∈ CWFlow.moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) ∧
      CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π))
        (Prod.mk π ⁻¹' U0) 0 = 0 ∧
      fderiv ℝ (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π))
        (Prod.mk π ⁻¹' U0)) 0 = ContinuousLinearMap.id ℝ 𝒬 := by
    intro π hπ
    have hπu : π ∈ u := hKu hπ
    have hF : IsOpen (Prod.mk π ⁻¹' U0) := isOpen_fibreP hU0 π
    have h0 : (0 : 𝒬) ∈ Prod.mk π ⁻¹' U0 := ⟨hπu, Metric.mem_ball_self hr₀⟩
    have hσπ : ContDiffOn ℝ ∞ (sigP d π) (Prod.mk π ⁻¹' U0) :=
      contDiffOn_sigP_slice hσJ π
    have hstarF : ∀ q ∈ Prod.mk π ⁻¹' U0, ∀ s ∈ Icc (0 : ℝ) 1, s • q ∈ Prod.mk π ⁻¹' U0 :=
      fun q hq s hs => hstar (π, q) hq s hs
    have hβπ : ContDiffOn ℝ ∞ (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) :=
      CWFlow.contDiffOn_radialPrimP hF hstarF hσπ
    have hlamF : ContDiffOn ℝ ∞ (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (Prod.mk π ⁻¹' U0) :=
      contDiff_lamCan.contDiffOn
    have hcl : ∀ q ∈ Prod.mk π ⁻¹' U0, extDeriv (sigP d π) q = 0 := fun q hq =>
      extDeriv_sigP hd π (hUO (π, q) hq)
    have hσ0 : sigP d π 0 = 0 := by
      ext w
      have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
      rw [hw, sigP_apply, omP_apply, Ups_zero,
        omForm_apply_of_antisymm (hd.om_antisymm (hKO π hπ)), hKs π hπ, sub_self]
      rfl
    have hβd : DifferentiableAt ℝ (CWFlow.radialPrimP (sigP d π)) 0 :=
      (hβπ.contDiffAt (hF.mem_nhds h0)).differentiableAt (by simp)
    have hdβ0 : extDeriv (CWFlow.toAlt1 (CWFlow.radialPrimP (sigP d π))) 0 = 0 := by
      ext w
      have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
      rw [hw, CWFlow.extDeriv_toAlt1 hβd,
        CWFlow.dOne_radialPrimP hF hstarF hσπ hcl h0, hσ0]
    have hgood : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : 𝒬)) ∈ CWFlow.moserGood (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
        (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) := fun t _ =>
      ⟨h0, CWFlow.iotaT_invertible t hdβ0 (CWFlow.curryLeft_lamCan_injective _)⟩
    have hzD := CWFlow.mem_moserDom_of_zero hF hlamF hβπ CWFlow.radialPrimP_zero hgood
    exact ⟨hπu, hzD, CWFlow.moserEnd_of_zero hF hlamF hβπ CWFlow.radialPrimP_zero hzD,
      CWFlow.fderiv_moserEnd_of_zero hF hlamF hβπ CWFlow.radialPrimP_zero
        (CWFlow.fderiv_radialPrimP_zero hF hstarF hσπ h0 hσ0) hgood⟩
  -- Step 4: the uniform radius
  have hKD : K ×ˢ ({0} : Set 𝒬) ⊆ DomSet d U0 := by
    rintro ⟨π, q⟩ ⟨hπ, hq⟩
    rw [mem_singleton_iff] at hq
    subst hq
    exact mem_DomSet.2 (key π hπ).2.1
  obtain ⟨u', v', hu', hv', hKu', h0v', huv'⟩ :=
    generalized_tube_lemma hK isCompact_singleton hDopen' hKD
  obtain ⟨ρ, hρ, hballρ⟩ := Metric.isOpen_iff.mp hv' 0 (h0v' (mem_singleton _))
  have hKρ : ∀ π ∈ K, ∀ q ∈ Metric.ball (0 : 𝒬) ρ, q ∈ CWFlow.moserDom
      (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) :=
    fun π hπ q hq => mem_DomSet.1 (huv' (mk_mem_prod (hKu' hπ) (hballρ hq)))
  refine ⟨ρ, hρ, DomSet d U0, hDopen', fun z hz => huv' (mk_mem_prod (hKu' hz.1) (hballρ hz.2)), fun π q => Ups π (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
    (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) q), ?_, ?_, ?_, ?_⟩
  · exact (contDiff_Ups (n := n) (ι := ι)).comp_contDiffOn (contDiffOn_fst.prodMk (hEnd : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d z.1)) (Prod.mk z.1 ⁻¹' U0) z.2) (DomSet d U0)))
  · intro π hπ
    obtain ⟨-, hzD, hz0, hfd⟩ := key π hπ
    have hF : IsOpen (Prod.mk π ⁻¹' U0) := isOpen_fibreP hU0 π
    have hβπ : ContDiffOn ℝ ∞ (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) :=
      CWFlow.contDiffOn_radialPrimP hF (fun q hq s hs => hstar (π, q) hq s hs)
        (contDiffOn_sigP_slice hσJ π)
    have hφd : DifferentiableAt ℝ (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
        (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0)) 0 :=
      ((CWFlow.contDiffOn_moserEnd hF contDiff_lamCan.contDiffOn hβπ).contDiffAt
        ((CWFlow.isOpen_moserDom hF contDiff_lamCan.contDiffOn hβπ).mem_nhds hzD)).differentiableAt
        (by simp)
    refine ⟨by simp only [hz0, Ups_zero], ?_⟩
    have h := (hasFDerivAt_Ups π (CWFlow.moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)
      (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) 0)).comp 0 hφd.hasFDerivAt
    rw [hfd, ContinuousLinearMap.comp_id] at h
    exact h.fderiv
  · intro π hπ q hq
    have hπu : π ∈ u := hKu hπ
    have hqD : q ∈ CWFlow.moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π))
        (Prod.mk π ⁻¹' U0) := hKρ π hπ q hq
    have hF : IsOpen (Prod.mk π ⁻¹' U0) := isOpen_fibreP hU0 π
    have hβπ : ContDiffOn ℝ ∞ (CWFlow.radialPrimP (sigP d π)) (Prod.mk π ⁻¹' U0) :=
      CWFlow.contDiffOn_radialPrimP hF (fun q hq s hs => hstar (π, q) hq s hs)
        (contDiffOn_sigP_slice hσJ π)
    have hmem := CWFlow.moserEnd_mem hF contDiff_lamCan.contDiffOn hβπ hqD
    exact hUO (π, _) hmem
  · intro π hπ q hq
    have hF : IsOpen (Prod.mk π ⁻¹' U0) := isOpen_fibreP hU0 π
    have hqD : q ∈ CWFlow.moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (CWFlow.radialPrimP (sigP d π))
        (Prod.mk π ⁻¹' U0) := hKρ π hπ q hq
    exact pullback2_moserEnd hd π hF (fun q hq => hUO (π, q) hq)
      (fun q hq s hs => hstar (π, q) hq s hs)
      (contDiffOn_sigP_slice hσJ π) hqD

/-- info: 'CWFlow.AK.exists_darbouxFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_darbouxFamily

end Main

end CWFlow.AK
