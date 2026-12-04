import CWFlow.Tier3.SymbolsH
import CWFlow.AK.PotJet
import CWFlow.Extension.GraphCoeff

/-!
# Coefficients of a Lagrangian graph in Darboux data (P14c1, part 2)

The variable-metric version of `Extension/GraphCoeff.lean`.  For the graph `w(x) = (x, Dφ(x)) ∈ 𝕎` in
`AKData` `d` over `Fin n ⊕ Fin n`, the induced metric, Christoffel symbols and `C` are written as functions of
`q = (x, ζ₁, ζ₂, ζ₃) ∈ QH n` (`lowH p`, `Extension/../Tier3/SymbolsH.lean`):

* `wPt q = (x, ζ₁) ∈ 𝕎` is the point of the graph,
* `dXq q a = (e_a, ζ₂(a, ·))` and `ddXq q a b = (0, ζ₃(a, b, ·))` are `∂_a X`, `∂_a ∂_b X`,
* `gQ, BQ, CQ, gamQ, cQ, ginvQ, volQ` are the literal analogues of `gH, BH, CH, gamH, cHZ, ginvZH, volH` of
  `ImmTensorsAK.lean` with `dXi`, `ddXi` replaced by `dXq`, `ddXq`.

All are smooth on the open set `UH O = {q | wPt q ∈ O}` (for `IsAK d O`), and `gSymH d p = … (lowH p)` etc.
are symbols of weight `0` on an admissible open set `A` (`AdmH O A`): `lowH '' A` lies in a compact subset
of `UH O`, and slot `0` is bounded.
-/

open scoped ContDiff Matrix

set_option linter.unusedSectionVars false

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ}

/-! ### Definitions -/

/-- The point `(x, ζ₁) ∈ 𝕎` of the graph. -/
noncomputable def wPt (q : QH n) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun a => q.1 a) (fun a => q.2.1 ![a]))

/-- `∂_a X^i` of the graph: `(e_a, ζ₂(a, ·))`. -/
noncomputable def dXq (q : QH n) (a : Fin n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun b => if a = b then 1 else 0) (fun b => q.2.2.1 ![a, b])

/-- `∂_a ∂_b X^i` of the graph: `(0, ζ₃(a, b, ·))`. -/
noncomputable def ddXq (q : QH n) (a b : Fin n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => 0) (fun c => q.2.2.2 ![a, b, c])

/-- The induced metric. -/
noncomputable def gQ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => ∑ i, ∑ j, d.h (wPt q) i j * dXq q a i * dXq q b j

/-- The Hessian of the map. -/
noncomputable def BQ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) (a b : Fin n) (k : Fin n ⊕ Fin n) : ℝ :=
  ddXq q a b k + ∑ i, ∑ j, chr d (wPt q) i j k * dXq q a i * dXq q b j

/-- The Lagrangian second fundamental form `C_{abc} = ω(∂_c X, B_{ab})`. -/
noncomputable def CQ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) (a b c : Fin n) : ℝ :=
  ∑ k, ∑ l, d.om (wPt q) k l * dXq q c k * BQ d q a b l

/-- The inverse induced metric as a 2-tensor. -/
noncomputable def ginvQ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) : Z n 2 :=
  WithLp.toLp 2 (fun I => (gQ d q)⁻¹ (I 0) (I 1))

/-- The induced metric as a 2-tensor. -/
noncomputable def gQZ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) : Z n 2 :=
  WithLp.toLp 2 (fun I => gQ d q (I 0) (I 1))

/-- `√det g`. -/
noncomputable def volQ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) : ℝ :=
  Real.sqrt (gQ d q).det

/-- The Christoffel symbols of the induced metric, order `(a, b, c)` (as `gamH`). -/
noncomputable def gamQ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) : Z n 3 :=
  WithLp.toLp 2 (fun I => ∑ e, (gQ d q)⁻¹ (I 2) e *
    ∑ i, ∑ j, d.h (wPt q) i j * BQ d q (I 0) (I 1) i * dXq q e j)

/-- `C` as a 3-tensor (as `cHZ`). -/
noncomputable def cQ (d : AKData (Fin n ⊕ Fin n)) (q : QH n) : Z n 3 :=
  WithLp.toLp 2 (fun I => CQ d q (I 0) (I 1) (I 2))

/-- The open set of `q` whose graph point lies in `O`. -/
def UH (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) : Set (QH n) := {q | wPt q ∈ O}

/-- `(x, ζ₁, ζ₂) ↦ (x, ζ₁, ζ₂, 0)`. -/
def embH (r : Q2H n) : QH n := (r.1, (r.2.1, (r.2.2, 0)))

/-- The part of `C` not involving `ζ₃`: `C` with `ζ₃` set to `0`. -/
noncomputable def fQ (d : AKData (Fin n ⊕ Fin n)) (r : Q2H n) : Z n 3 := cQ d (embH r)

/-! ### Smoothness -/

theorem contDiff_wPt : ContDiff ℝ ∞ (wPt : QH n → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := by
  refine contDiff_piLp' (𝕜 := ℝ) 2 fun i => ?_
  rcases i with a | a
  · exact (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact (contDiff_coord (n := n) (m := 1) ![a]).comp (contDiff_fst.comp contDiff_snd)

theorem isOpen_UH {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hO : IsOpen O) :
    IsOpen (UH n O) := hO.preimage contDiff_wPt.continuous

theorem cd_dXq (a : Fin n) (i : Fin n ⊕ Fin n) : ContDiff ℝ ∞ (fun q : QH n => dXq q a i) := by
  rcases i with b | b
  · exact contDiff_const
  · exact (contDiff_coord (n := n) (m := 2) ![a, b]).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))

theorem cd_ddXq (a b : Fin n) (i : Fin n ⊕ Fin n) : ContDiff ℝ ∞ (fun q : QH n => ddXq q a b i) := by
  rcases i with c | c
  · exact contDiff_const
  · exact (contDiff_coord (n := n) (m := 3) ![a, b, c]).comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

theorem cdOnH {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (h : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    ContDiffOn ℝ ∞ f s := fun x hx => (h x hx).contDiffWithinAt

section smooth

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}

theorem cdAt_comp_wPt {F : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {q : QH n}
    (hF : ContDiffAt ℝ ∞ F (wPt q)) : ContDiffAt ℝ ∞ (fun q : QH n => F (wPt q)) q :=
  hF.comp q contDiff_wPt.contDiffAt

theorem cdAt_h (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) (i j : Fin n ⊕ Fin n) :
    ContDiffAt ℝ ∞ (fun q : QH n => d.h (wPt q) i j) q :=
  cdAt_comp_wPt (F := fun y => d.h y i j) (pj_cd_h hd hq i j)

theorem cdAt_om (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) (i j : Fin n ⊕ Fin n) :
    ContDiffAt ℝ ∞ (fun q : QH n => d.om (wPt q) i j) q :=
  cdAt_comp_wPt (F := fun y => d.om y i j) (pj_cd_om hd hq i j)

theorem cdAt_chr (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) (i j k : Fin n ⊕ Fin n) :
    ContDiffAt ℝ ∞ (fun q : QH n => chr d (wPt q) i j k) q :=
  cdAt_comp_wPt (F := fun y => chr d y i j k) (pj_cd_chr hd hq i j k)

theorem cdAt_gQ (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun q : QH n => gQ d q a b) q := by
  unfold gQ
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((cdAt_h hd hq i j).mul (cd_dXq a i).contDiffAt).mul (cd_dXq b j).contDiffAt

theorem gQ_posDef (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) : (gQ d q).PosDef := by
  set B : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.of fun i a => dXq q a i with hB
  have hg : gQ d q = Bᴴ * d.h (wPt q) * B := by
    ext a b
    simp only [gQ, Matrix.mul_apply, Matrix.conjTranspose_apply, hB, Matrix.of_apply, star_trivial,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hinj : Function.Injective B.mulVec := by
    intro v w hvw
    funext b
    have := congrFun hvw (Sum.inl b)
    simpa [Matrix.mulVec, dotProduct, hB, dXq] using this
  rw [hg]
  exact (hd.h_pos _ hq).conjTranspose_mul_mul_same hinj

theorem cdAt_ginv (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun q : QH n => (gQ d q)⁻¹ a b) q :=
  iv_cd_inv (f := fun q : QH n => gQ d q) (fun k l => cdAt_gQ hd hq k l)
    ((Matrix.isUnit_iff_isUnit_det _).1 (gQ_posDef hd hq).isUnit) a b

theorem cdAt_vol (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) :
    ContDiffAt ℝ ∞ (fun q : QH n => volQ d q) q :=
  (iv_cd_det (f := fun q : QH n => gQ d q) (fun k l => cdAt_gQ hd hq k l)).sqrt
    (gQ_posDef hd hq).det_pos.ne'

theorem cdAt_BQ (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) (a b : Fin n) (k : Fin n ⊕ Fin n) :
    ContDiffAt ℝ ∞ (fun q : QH n => BQ d q a b k) q := by
  unfold BQ
  exact (cd_ddXq a b k).contDiffAt.add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((cdAt_chr hd hq i j k).mul (cd_dXq a i).contDiffAt).mul (cd_dXq b j).contDiffAt)

theorem cdAt_CQ (hd : IsAK d O) {q : QH n} (hq : q ∈ UH n O) (a b c : Fin n) :
    ContDiffAt ℝ ∞ (fun q : QH n => CQ d q a b c) q := by
  unfold CQ
  exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
    ((cdAt_om hd hq k l).mul (cd_dXq c k).contDiffAt).mul (cdAt_BQ hd hq a b l)

theorem cdOn_gQZ (hd : IsAK d O) : ContDiffOn ℝ ∞ (gQZ d) (UH n O) :=
  contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun _ => cdOnH fun _ hq => cdAt_gQ hd hq _ _

theorem cdOn_ginvQ (hd : IsAK d O) : ContDiffOn ℝ ∞ (ginvQ d) (UH n O) :=
  contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun _ => cdOnH fun _ hq => cdAt_ginv hd hq _ _

theorem cdOn_volQ (hd : IsAK d O) : ContDiffOn ℝ ∞ (volQ d) (UH n O) :=
  cdOnH fun _ hq => cdAt_vol hd hq

theorem cdOn_cQ (hd : IsAK d O) : ContDiffOn ℝ ∞ (cQ d) (UH n O) :=
  contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun _ => cdOnH fun _ hq => cdAt_CQ hd hq _ _ _

theorem cdOn_gamQ (hd : IsAK d O) : ContDiffOn ℝ ∞ (gamQ d) (UH n O) := by
  refine contDiffOn_piLp' (𝕜 := ℝ) (p := 2) fun I => cdOnH fun q hq => ?_
  show ContDiffAt ℝ ∞ (fun q : QH n => ∑ e, (gQ d q)⁻¹ (I 2) e *
    ∑ i, ∑ j, d.h (wPt q) i j * BQ d q (I 0) (I 1) i * dXq q e j) q
  refine ContDiffAt.sum fun e _ => (cdAt_ginv hd hq (I 2) e).mul ?_
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((cdAt_h hd hq i j).mul (cdAt_BQ hd hq (I 0) (I 1) i)).mul (cd_dXq e j).contDiffAt

end smooth

/-! ### The decomposition `C = ζ₃ + F(x, ζ₁, ζ₂)` -/

theorem cQ_eq_of_darboux {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {q : QH n} (hq : q ∈ UH n O) :
    cQ d q = q.2.2.2 + fQ d (prH q) := by
  ext I
  show CQ d q (I 0) (I 1) (I 2) = q.2.2.2 I + CQ d (embH (prH q)) (I 0) (I 1) (I 2)
  have hI : I = ![I 0, I 1, I 2] := by
    funext i; fin_cases i <;> rfl
  have hw : wPt (embH (prH q)) = wPt q := rfl
  have hdx : ∀ a, dXq (embH (prH q)) a = dXq q a := fun a => rfl
  unfold CQ
  have hom : d.om (wPt q) = omegaCan n := hd.om_can _ hq
  have key : ∑ k, ∑ l, d.om (wPt q) k l * dXq q (I 2) k * ddXq q (I 0) (I 1) l = q.2.2.2 I := by
    rw [hom]
    conv_rhs => rw [hI]
    simp [Fintype.sum_sum_type, omegaCan, Matrix.fromBlocks, dXq, ddXq, Matrix.one_apply]
  have hB : ∀ l, BQ d q (I 0) (I 1) l =
      BQ d (embH (prH q)) (I 0) (I 1) l + ddXq q (I 0) (I 1) l := by
    intro l
    have h0 : ddXq (embH (prH q)) (I 0) (I 1) l = 0 := by
      rcases l with c | c <;> simp [ddXq, embH, prH_apply]
    unfold BQ
    rw [h0, zero_add, add_comm]
    rfl
  have e1 : ∀ k l, d.om (wPt q) k l * dXq q (I 2) k * BQ d q (I 0) (I 1) l =
      d.om (wPt q) k l * dXq q (I 2) k * BQ d (embH (prH q)) (I 0) (I 1) l +
      d.om (wPt q) k l * dXq q (I 2) k * ddXq q (I 0) (I 1) l := fun k l => by
    rw [hB l, mul_add]
  simp only [e1, Finset.sum_add_distrib, key]
  rw [add_comm]
  rfl

/-- The open set of `r = (x, ζ₁, ζ₂)` whose graph point lies in `O`. -/
def U2H (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) : Set (Q2H n) := embH ⁻¹' UH n O

theorem contDiff_embH : ContDiff ℝ ∞ (embH : Q2H n → QH n) := by
  unfold embH
  exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))

theorem isOpen_U2H {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hO : IsOpen O) :
    IsOpen (U2H n O) := (isOpen_UH hO).preimage contDiff_embH.continuous

theorem cdOn_fQ {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsAK d O) : ContDiffOn ℝ ∞ (fQ d) (U2H n O) :=
  (cdOn_cQ hd).comp contDiff_embH.contDiffOn (fun _ hr => hr)

/-! ### Admissible sets and the symbols -/

/-- An open set `A` of jet space on which the graph point stays in a compact subset of `O` (so all
coefficients are smooth with bounded derivatives) and the value slot is bounded. -/
structure AdmH (O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (A : Set (P n N)) : Prop where
  isOpen : IsOpen A
  compact : ∃ K : Set (QH n), IsCompact K ∧ K ⊆ UH n O ∧ lowH '' A ⊆ K
  slot0 : ∃ C : ℝ, ∀ p ∈ A, ‖p.2 0‖ ≤ C

theorem slotOrZero_fin (m : Fin (N + 1)) (p : P n N) : slotOrZero (n := n) N (m : ℕ) p = p.2 m := by
  unfold slotOrZero
  rw [dif_pos m.2]
  rfl

theorem norm_slotOrZero_le (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (p : P n N) :
    ‖slotOrZero (n := n) N k p‖ ≤ ‖(lowH p : QH n)‖ := by
  interval_cases k
  · show ‖(lowH p : QH n).2.1‖ ≤ ‖(lowH p : QH n)‖
    exact (norm_fst_le _).trans (norm_snd_le _)
  · show ‖(lowH p : QH n).2.2.1‖ ≤ ‖(lowH p : QH n)‖
    exact ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _)
  · show ‖(lowH p : QH n).2.2.2‖ ≤ ‖(lowH p : QH n)‖
    exact ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le _)

theorem AdmH.hlow {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {A : Set (P n N)} (h : AdmH O A) :
    ∀ m : Fin (N + 1), (m : ℕ) ≤ 3 → ∃ K : ℝ, ∀ p ∈ A, ‖p.2 m‖ ≤ K := by
  obtain ⟨K, hK, -, hAK⟩ := h.compact
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨C0, hC0⟩ := h.slot0
  intro m hm
  by_cases h0 : (m : ℕ) = 0
  · have : m = 0 := Fin.ext h0
    subst this
    exact ⟨C0, hC0⟩
  · refine ⟨M, fun p hp => ?_⟩
    rw [← slotOrZero_fin]
    exact (norm_slotOrZero_le _ (by omega) hm p).trans (hM _ (hAK ⟨p, hp, rfl⟩))

theorem AdmH.symbol {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {A : Set (P n N)} (h : AdmH O A)
    (hO : IsOpen O) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : QH n → W}
    (hc : ContDiffOn ℝ ∞ c (UH n O)) : IsSymbol A 0 0 (fun p : P n N => c (lowH p)) := by
  obtain ⟨K, hK, hKU, hAK⟩ := h.compact
  exact isSymbol_compH h.isOpen (isOpen_UH hO) hK hKU hAK hc

/-- The induced metric on jet space. -/
noncomputable def gSymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : Z n 2 := gQZ d (lowH p)
/-- The inverse induced metric on jet space. -/
noncomputable def ginvSymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : Z n 2 := ginvQ d (lowH p)
/-- `√det g` on jet space. -/
noncomputable def volSymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : ℝ := volQ d (lowH p)
/-- The Christoffel symbols of the graph on jet space. -/
noncomputable def gamSymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : Z n 3 := gamQ d (lowH p)
/-- `C` of the graph on jet space (`ζ₃` plus a function of `(x, ζ₁, ζ₂)`, see `c0SymH_eq`). -/
noncomputable def c0SymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : Z n 3 := cQ d (lowH p)
/-- The part of `C` not involving `ζ₃`. -/
noncomputable def fSymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : Z n 3 := fQ d (prH (lowH p))

section symbols

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {A : Set (P n N)}

theorem isSymbol_gSymH (hd : IsAK d O) (h : AdmH O A) : IsSymbol A 0 0 (gSymH d : P n N → Z n 2) :=
  h.symbol hd.isOpen (cdOn_gQZ hd)

theorem isSymbol_ginvSymH (hd : IsAK d O) (h : AdmH O A) :
    IsSymbol A 0 0 (ginvSymH d : P n N → Z n 2) :=
  h.symbol hd.isOpen (cdOn_ginvQ hd)

theorem isSymbol_volSymH (hd : IsAK d O) (h : AdmH O A) :
    IsSymbol A 0 0 (volSymH d : P n N → ℝ) :=
  h.symbol hd.isOpen (cdOn_volQ hd)

theorem isSymbol_gamSymH (hd : IsAK d O) (h : AdmH O A) :
    IsSymbol A 0 0 (gamSymH d : P n N → Z n 3) :=
  h.symbol hd.isOpen (cdOn_gamQ hd)

theorem isSymbol_c0SymH (hd : IsAK d O) (h : AdmH O A) :
    IsSymbol A 0 0 (c0SymH d : P n N → Z n 3) :=
  h.symbol hd.isOpen (cdOn_cQ hd)

theorem isSymbol_fSymH (hd : IsAK d O) (h : AdmH O A) :
    IsSymbol A 0 0 (fSymH d : P n N → Z n 3) :=
  h.symbol hd.isOpen (c := fun q => fQ d (prH q))
    ((cdOn_fQ hd).comp prH.contDiff.contDiffOn (fun _ hq => hq))

/-- The total derivative of `fSymH` is a symbol of weight `0`: it involves only `ζ₁, ζ₂, ζ₃`. -/
theorem isSymbol_totalD_fSymH (hd : IsAK d O) (h : AdmH O A) :
    IsSymbol A 0 0 (totalD (fSymH d : P n N → Z n 3)) := by
  obtain ⟨K, hK, hKU, hAK⟩ := h.compact
  exact isSymbol_totalD_compH h.isOpen (isOpen_U2H hd.isOpen) hK (fun q hq => (hKU hq : wPt q ∈ O)) hAK
    (cdOn_fQ hd)

/-- `C = ζ₃ + F(x, ζ₁, ζ₂)` along an admissible set (Darboux data). -/
theorem c0SymH_eq (hd : IsDarboux d O) (h : AdmH O A) {p : P n N} (hp : p ∈ A) :
    c0SymH d p = slotN 3 p + fSymH d p := by
  obtain ⟨K, hK, hKU, hAK⟩ := h.compact
  have := cQ_eq_of_darboux hd (hKU (hAK ⟨p, hp, rfl⟩))
  rw [c0SymH, this]
  rfl

end symbols

/-- info: 'CWFlow.AK.isSymbol_gamSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_gamSymH

end CWFlow.AK
