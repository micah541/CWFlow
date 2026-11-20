import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Almost Kähler data and the geometry of an immersion, in coordinates (tier 2, blueprint §2)

The ambient space is `W = EuclideanSpace ℝ ι` for a finite index type `ι`; the ambient fields are matrices:
`h y` (the metric, `h(u, w) = uᵀ h w`), `J y` (the almost complex structure acting on column vectors) and `ω y`
(the symplectic form `om`, `ω(u, w) = uᵀ (om y) w`; the field is called `om` because `ω` is a token). Working with matrices keeps every derivative a derivative of a scalar
function of `y` (`pd`), which avoids the nested `→L` types whose instance search fails (see `notes/PLAN.md`).

* `AKData`, `IsAK` (blueprint Def. `def:AK`): `J² = −1`, `h(Ju, Jw) = h(u, w)`, `ω(u, w) = h(Ju, w)`, `dω = 0`.
* `chr` : the Christoffel symbols `Γ^k_{ij}` of `h`.
* For `X : ℝⁿ → W` (blueprint Def. `def:geom`): `dXi`, `ddXi` (coordinate derivatives), `gH` (induced metric),
  `BH` (Hessian of the map, `B = D²X + Γ(DX, DX)`), `CH` (Lagrangian second fundamental form
  `C_{abc} = ω(∂_c X, B_{ab})`), `muH` (`μ_c = −g^{ab} C_{abc}`), `volH = √det g`,
  `potH = div_g(g⁻¹ μ)`, `velH = J DX(g⁻¹ d pot)`, and `IsLagH`.
* Darboux data (`ι = Fin n ⊕ Fin n`, `ω = ω_can`, `ω_can((a, α), (b, β)) = β(a) − α(b)`): `omegaCan`,
  `IsDarboux`, and the graph `graphH φ x = (x, Dφ(x))`.

Conventions follow the blueprint (and the paper), not the tier-1 code: see blueprint Remark `rem:dict`.
These are definitions only; the facts are proved in the other files of `CWFlow/AK/`.
-/

open scoped ContDiff Matrix

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The `a`-th coordinate vector of `ℝⁿ`. -/
noncomputable abbrev ebn (a : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single a (1 : ℝ)

/-- The `i`-th coordinate vector of `W`. -/
noncomputable abbrev ebW (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)

/-- The partial derivative `∂_i f(y)` of a scalar function on `W`. -/
noncomputable def pd (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  fderiv ℝ f y (ebW i)

/-- Ambient fields on `W`, as matrices. -/
structure AKData (ι : Type*) [Fintype ι] where
  /-- the metric, `h(u, w) = uᵀ h w` -/
  h : EuclideanSpace ℝ ι → Matrix ι ι ℝ
  /-- the almost complex structure -/
  J : EuclideanSpace ℝ ι → Matrix ι ι ℝ
  /-- the symplectic form, `ω(u, w) = uᵀ ω w` -/
  om : EuclideanSpace ℝ ι → Matrix ι ι ℝ

/-- Almost Kähler data on the open set `O` (blueprint Def. `def:AK`). -/
structure IsAK (d : AKData ι) (O : Set (EuclideanSpace ℝ ι)) : Prop where
  isOpen : IsOpen O
  smooth_h : ∀ i j, ContDiffOn ℝ ∞ (fun y => d.h y i j) O
  smooth_J : ∀ i j, ContDiffOn ℝ ∞ (fun y => d.J y i j) O
  smooth_om : ∀ i j, ContDiffOn ℝ ∞ (fun y => d.om y i j) O
  h_symm : ∀ y ∈ O, (d.h y)ᵀ = d.h y
  h_pos : ∀ y ∈ O, (d.h y).PosDef
  J_sq : ∀ y ∈ O, d.J y * d.J y = -1
  h_J : ∀ y ∈ O, (d.J y)ᵀ * d.h y * d.J y = d.h y
  om_eq : ∀ y ∈ O, d.om y = (d.J y)ᵀ * d.h y
  closed : ∀ y ∈ O, ∀ i j k,
    pd (fun y' => d.om y' j k) y i + pd (fun y' => d.om y' k i) y j + pd (fun y' => d.om y' i j) y k = 0

/-- The Christoffel symbols `Γ^k_{ij} = ½ h^{kl}(∂_i h_{jl} + ∂_j h_{il} − ∂_l h_{ij})`. -/
noncomputable def chr (d : AKData ι) (y : EuclideanSpace ℝ ι) (i j k : ι) : ℝ :=
  ∑ l, (d.h y)⁻¹ k l * ((pd (fun y' => d.h y' j l) y i + pd (fun y' => d.h y' i l) y j -
    pd (fun y' => d.h y' i j) y l) / 2)

/-! ### The geometry of an immersion `X : ℝⁿ → W` -/

/-- `∂_a X^i`. -/
noncomputable def dXi (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin n))
    (a : Fin n) (i : ι) : ℝ :=
  fderiv ℝ X x (ebn a) i

/-- `∂_a ∂_b X^i`. -/
noncomputable def ddXi (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin n))
    (a b : Fin n) (i : ι) : ℝ :=
  fderiv ℝ (fderiv ℝ X) x (ebn a) (ebn b) i

/-- The induced metric `g_{ab} = h(∂_a X, ∂_b X)`. -/
noncomputable def gH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => ∑ i, ∑ j, d.h (X x) i j * dXi X x a i * dXi X x b j

/-- The Hessian of the map, `B^k_{ab} = ∂_a ∂_b X^k + Γ^k_{ij} ∂_a X^i ∂_b X^j`. -/
noncomputable def BH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) (k : ι) : ℝ :=
  ddXi X x a b k + ∑ i, ∑ j, chr d (X x) i j k * dXi X x a i * dXi X x b j

/-- The Lagrangian second fundamental form `C_{abc} = ω(∂_c X, B_{ab})`. -/
noncomputable def CH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) : ℝ :=
  ∑ k, ∑ l, d.om (X x) k l * dXi X x c k * BH d X x a b l

/-- The mean curvature form `μ_c = −g^{ab} C_{abc}` (`= ω(H, ∂_c X)` for a Lagrangian immersion). -/
noncomputable def muH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (c : Fin n) : ℝ :=
  -∑ a, ∑ b, (gH d X x)⁻¹ a b * CH d X x a b c

/-- `√det g`. -/
noncomputable def volH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (gH d X x).det

/-- The potential `div_g(g⁻¹ μ) = (√det g)⁻¹ ∂_a(√det g g^{ab} μ_b)` (`= div(JH)` for a Lagrangian immersion). -/
noncomputable def potH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (volH d X x)⁻¹ * ∑ a, fderiv ℝ (fun x' => volH d X x' * ∑ b, (gH d X x')⁻¹ a b * muH d X x' b) x (ebn a)

/-- The velocity `J DX(g⁻¹ d pot)` (`= J∇div(JH)`), with components indexed by `ι`. -/
noncomputable def velH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ∑ k, d.J (X x) i k *
    ∑ a, ∑ b, dXi X x a k * (gH d X x)⁻¹ a b * fderiv ℝ (potH d X) x (ebn b)

/-- `X` is a Lagrangian immersion on `U`: smooth, injective derivative, `ω(∂_a X, ∂_b X) = 0`. -/
structure IsLagH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ X U
  inj : ∀ x ∈ U, Function.Injective (fderiv ℝ X x)
  lag : ∀ x ∈ U, ∀ a b, ∑ k, ∑ l, d.om (X x) k l * dXi X x a k * dXi X x b l = 0

/-! ### Darboux data -/

/-- `ω_can((a, α), (b, β)) = β(a) − α(b)` on `ℝⁿ × ℝⁿ`, indexed by `Fin n ⊕ Fin n`. -/
def omegaCan (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Darboux data on `O ⊆ ℝⁿ × ℝⁿ` (blueprint Def. `def:AK`): almost Kähler data with `ω = ω_can`. -/
structure IsDarboux (d : AKData (Fin n ⊕ Fin n)) (O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) : Prop extends IsAK d O where
  om_can : ∀ y ∈ O, d.om y = omegaCan n

/-- The graph `X_φ(x) = (x, Dφ(x))` (blueprint §`ss:graphs`). -/
noncomputable def graphH (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun a => x a) (fun a => fderiv ℝ φ x (ebn a)))

end CWFlow.AK
