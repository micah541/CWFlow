import CWFlow.AK.InvarianceDiv
import CWFlow.Extension.PullZ

/-!
# Coordinate tensors of an immersion in an almost Kähler target (P14a, part 1: definitions, smoothness)

The variable-metric version of tier 1's `CWFlow/Extension/ImmCoord.lean` and `ImmSmooth.lean`.
For `X : ℝⁿ → W` and `AKData` `d` (`d.h` variable metric, `d.om = hᵀJ`-form):

* `ginvZH d X x`: the inverse induced metric `g⁻¹` (`gH`) as a 2-tensor;
* `gamH d X x`: Christoffel symbols of the induced metric, `Γ^c_{ab} = g^{ce} h(B_{ab}, ∂_e X)` with `B = BH`
  the ambient-covariant Hessian of the map (the tangential part of `∇_a ∂_b X`; this is the Levi-Civita
  connection of `g`), index order `(a, b, c)`;
* `cHZ d X x`: `C = CH` as a 3-tensor (`C(a,b,c) = ω(∂_c X, B_{ab})`);
* `SXH d X k = ∇^k C` (derivative indices first), `∇S = DS − Γ · S` using `curryZ`, `actG`;
* `eDensH d X k = |∇^k C|²_g √det g` (`k` derivatives, as in tier 1's `eDens`) and `aNormSqH = |C|²_g`.

The hypotheses are `hd : IsAK d O`, `hX : IsLagH d X Ω`, `hXO : ∀ x ∈ Ω, X x ∈ O`.
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false

namespace CWFlow.AK

open CWFlow.Extension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The inverse induced metric as a 2-tensor. -/
noncomputable def ginvZH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : Z n 2 :=
  WithLp.toLp 2 (fun I => (gH d X x)⁻¹ (I 0) (I 1))

/-- The Christoffel symbols of the induced metric, `Γ^c_{ab} = g^{ce} h(B_{ab}, ∂_e X)`, order `(a, b, c)`. -/
noncomputable def gamH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : Z n 3 :=
  WithLp.toLp 2 (fun I => ∑ e, (gH d X x)⁻¹ (I 2) e *
    ∑ i, ∑ j, d.h (X x) i j * BH d X x (I 0) (I 1) i * dXi X x e j)

/-- `C = CH` as a 3-tensor. -/
noncomputable def cHZ (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : Z n 3 :=
  WithLp.toLp 2 (fun I => CH d X x (I 0) (I 1) (I 2))

/-- `∇^k C`, with `k + 3` indices, the derivative indices first. -/
noncomputable def SXH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) :
    (k : ℕ) → EuclideanSpace ℝ (Fin n) → Z n (k + 3)
  | 0 => cHZ d X
  | k + 1 => fun x => curryZ (fderiv ℝ (SXH d X k) x) - actG (gamH d X x) (SXH d X k x)

theorem SXH_zero (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) :
    SXH d X 0 = cHZ d X := rfl

theorem SXH_succ (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    SXH d X (k + 1) x = curryZ (fderiv ℝ (SXH d X k) x) - actG (gamH d X x) (SXH d X k x) := rfl

/-- The energy density `|∇^k C|²_g √det g`. -/
noncomputable def eDensH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gNormSq (ginvZH d X x) (SXH d X k x) * volH d X x

/-- `|C|²_g`. -/
noncomputable def aNormSqH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gNormSq (ginvZH d X x) (cHZ d X x)

theorem ginvZH_eq (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : ginvZH d X x = toZ2 (gH d X x)⁻¹ := rfl

theorem gamH_apply (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) :
    gamH d X x ![a, b, c] = ∑ e, (gH d X x)⁻¹ c e *
      ∑ i, ∑ j, d.h (X x) i j * BH d X x a b i * dXi X x e j := rfl

theorem cHZ_apply (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) :
    cHZ d X x ![a, b, c] = CH d X x a b c := rfl

/-! ### Smoothness -/

section smooth

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem contDiffOn_of_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (h : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    ContDiffOn ℝ ∞ f s := fun x hx => (h x hx).contDiffWithinAt

theorem contDiffOn_gH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun x => gH d X x a b) Ω :=
  contDiffOn_of_at fun _ hx => iv_cd_gH hd hX hXO hx a b

theorem contDiffOn_volH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) :
    ContDiffOn ℝ ∞ (volH d X) Ω :=
  contDiffOn_of_at fun _ hx => iv_cd_vol hd hX hXO hx

theorem contDiffOn_ginvZH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) :
    ContDiffOn ℝ ∞ (ginvZH d X) Ω :=
  contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun I =>
    contDiffOn_of_at fun _ hx => iv_cd_ginv hd hX hXO hx (I 0) (I 1)

theorem contDiffOn_gamH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) :
    ContDiffOn ℝ ∞ (gamH d X) Ω := by
  refine contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun I => contDiffOn_of_at fun x hx => ?_
  show ContDiffAt ℝ ∞ (fun x' => ∑ e, (gH d X x')⁻¹ (I 2) e *
    ∑ i, ∑ j, d.h (X x') i j * BH d X x' (I 0) (I 1) i * dXi X x' e j) x
  refine ContDiffAt.sum fun e _ => (iv_cd_ginv hd hX hXO hx (I 2) e).mul ?_
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((iv_cd_h hd hX hXO hx i j).mul (iv_cd_BH hd hX hXO hx (I 0) (I 1) i)).mul (iv_cd_dXi hX hx e j)

theorem contDiffOn_cHZ (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) :
    ContDiffOn ℝ ∞ (cHZ d X) Ω :=
  contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun I =>
    contDiffOn_of_at fun _ hx => iv_cd_CH hd hX hXO hx (I 0) (I 1) (I 2)

theorem contDiffOn_SXH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (k : ℕ) :
    ContDiffOn ℝ ∞ (SXH d X k) Ω := by
  induction k with
  | zero => exact contDiffOn_cHZ hd hX hXO
  | succ k ih =>
    have h1 : ContDiffOn ℝ ∞ (fun x => curryZ (fderiv ℝ (SXH d X k) x)) Ω :=
      curryZ.contDiff.comp_contDiffOn (ih.fderiv_of_isOpen hX.isOpen (by simp))
    have h2 : ContDiffOn ℝ ∞ (fun x => actG (gamH d X x) (SXH d X k x)) Ω :=
      (actG.contDiff.comp_contDiffOn (contDiffOn_gamH hd hX hXO)).clm_apply ih
    exact h1.sub h2

theorem contDiffOn_eDensH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (k : ℕ) :
    ContDiffOn ℝ ∞ (eDensH d X k) Ω := by
  have h := (contDiff_gNormSq (n := n) (m := k + 3)).comp_contDiffOn
    ((contDiffOn_ginvZH hd hX hXO).prodMk (contDiffOn_SXH hd hX hXO k))
  exact h.mul (contDiffOn_volH hd hX hXO)

theorem contDiffOn_aNormSqH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) :
    ContDiffOn ℝ ∞ (aNormSqH d X) Ω := by
  have h := (contDiff_gNormSq (n := n) (m := 3)).comp_contDiffOn
    ((contDiffOn_ginvZH hd hX hXO).prodMk (contDiffOn_cHZ hd hX hXO))
  exact h

end smooth

/-- info: 'CWFlow.AK.contDiffOn_SXH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_SXH

/-- info: 'CWFlow.AK.contDiffOn_eDensH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_eDensH

/-- info: 'CWFlow.AK.contDiffOn_aNormSqH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_aNormSqH

end CWFlow.AK
