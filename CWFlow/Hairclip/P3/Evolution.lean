import CWFlow.Hairclip.P3.Fields

/-!
# WP-27, Step 1 of Proposition 1 (`author_items.tex` l.60–62): the evolution of `φ_j`

With `ζ = −h_x φ_2` and the cubic `Q_j = Σ c_{ikl} φ_i φ_k φ_l` (`i + k + l = j + 2`), for every `j`:
`∂_t φ_j = −φ_{j+4} + Q_j + ζ φ_{j+1}`, `Q_0 = −κ² φ_2`, `Q_{j+1} = ∂_s Q_j − κ φ_2 φ_{j+1}`.
`Q_j` is carried as a list of monomials `(c, i, k, l)`; `∂_s` acts on a monomial by the product rule.
Algebraic cofactors from `lean_wp/WP27/tools/cofactor.py` (sympy).
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

/-- A cubic monomial `c φ_i φ_k φ_l`. -/
abbrev Mono := ℤ × ℕ × ℕ × ℕ

/-- Evaluation of a list of monomials. -/
def qev (Φ : ℕ → ℝ × ℝ → ℝ) (L : List Mono) (q : ℝ × ℝ) : ℝ :=
  (L.map fun m => (m.1 : ℝ) * Φ m.2.1 q * Φ m.2.2.1 q * Φ m.2.2.2 q).sum

/-- `∂_s` of a monomial (product rule, `∂_s φ_i = φ_{i+1}`). -/
def dsM (m : Mono) : List Mono :=
  [(m.1, m.2.1 + 1, m.2.2.1, m.2.2.2), (m.1, m.2.1, m.2.2.1 + 1, m.2.2.2), (m.1, m.2.1, m.2.2.1, m.2.2.2 + 1)]

/-- `∂_s` of a list. -/
def dsL (L : List Mono) : List Mono := L.flatMap dsM

/-- `Q_j` (l.60, l.62): `Q_0 = −φ_0 φ_0 φ_2`, `Q_{j+1} = ∂_s Q_j − φ_0 φ_2 φ_{j+1}`. -/
def Qs : ℕ → List Mono
  | 0 => [(-1, 0, 0, 2)]
  | j + 1 => dsL (Qs j) ++ [(-1, 0, 2, j + 1)]

section qev
variable {Φ : ℕ → ℝ × ℝ → ℝ} {q : ℝ × ℝ}

theorem qev_nil : qev Φ [] q = 0 := by simp [qev]

theorem qev_cons (m : Mono) (L : List Mono) :
    qev Φ (m :: L) q = (m.1 : ℝ) * Φ m.2.1 q * Φ m.2.2.1 q * Φ m.2.2.2 q + qev Φ L q := by simp [qev]

theorem qev_append (L₁ L₂ : List Mono) : qev Φ (L₁ ++ L₂) q = qev Φ L₁ q + qev Φ L₂ q := by
  simp [qev, List.map_append, List.sum_append]

theorem dsL_nil : dsL [] = [] := rfl

theorem dsL_cons (m : Mono) (L : List Mono) : dsL (m :: L) = dsM m ++ dsL L := by simp [dsL]

end qev

/-- **Weight**: every monomial of `Q_j` has `i + k + l = j + 2` (l.60). -/
theorem Qs_deg : ∀ j : ℕ, ∀ m ∈ Qs j, m.2.1 + m.2.2.1 + m.2.2.2 = j + 2 := by
  intro j
  induction j with
  | zero => intro m hm; simp [Qs] at hm; subst hm; rfl
  | succ j ih =>
    intro m hm
    simp only [Qs, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · simp only [dsL, List.mem_flatMap] at hm
      obtain ⟨m0, hm0, hm⟩ := hm
      have := ih m0 hm0
      simp only [dsM, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm <;> subst hm <;> simp <;> omega
    · subst hm; simp; omega

variable {t₁ a b : ℝ} {h : ℝ × ℝ → ℝ}

section smooth
variable (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h)
include ht hab hh

theorem sm_qev (L : List Mono) : Sm t₁ a b (qev (Phi t₁ a b h) L) := by
  induction L with
  | nil =>
    have : qev (Phi t₁ a b h) [] = fun _ => 0 := funext fun q => qev_nil
    rw [this]; exact contDiffOn_const
  | cons m L ih =>
    have : qev (Phi t₁ a b h) (m :: L) = fun q => (m.1 : ℝ) * Phi t₁ a b h m.2.1 q * Phi t₁ a b h m.2.2.1 q *
        Phi t₁ a b h m.2.2.2 q + qev (Phi t₁ a b h) L q := funext fun q => qev_cons m L
    rw [this]
    exact (((contDiffOn_const.mul (sm_Phi ht hab hh _)).mul (sm_Phi ht hab hh _)).mul (sm_Phi ht hab hh _)).add ih

/-- `∂_x Q = V ∂_s Q` for a list of monomials. -/
theorem hasDeriv_qev (L : List Mono) {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    HasDerivWithinAt (fun y => qev (Phi t₁ a b h) L (t, y))
      (Vf t₁ a b h (t, x) * qev (Phi t₁ a b h) (dsL L) (t, x)) (Icc a b) x := by
  induction L with
  | nil =>
    simp only [qev_nil, dsL_nil, mul_zero]; exact hasDerivWithinAt_const _ _ _
  | cons m L ih =>
    have hd : ∀ i, HasDerivWithinAt (fun y => Phi t₁ a b h i (t, y))
        (Vf t₁ a b h (t, x) * Phi t₁ a b h (i + 1) (t, x)) (Icc a b) x := fun i => by
      have := hx_of (sm_Phi ht hab hh i) hq
      rwa [pdx_Phi i hq] at this
    have e : (fun y => qev (Phi t₁ a b h) (m :: L) (t, y)) = fun y => (m.1 : ℝ) * Phi t₁ a b h m.2.1 (t, y) *
        Phi t₁ a b h m.2.2.1 (t, y) * Phi t₁ a b h m.2.2.2 (t, y) + qev (Phi t₁ a b h) L (t, y) :=
      funext fun y => qev_cons m L
    rw [e]
    refine ((((hasDerivWithinAt_const x (Icc a b) (m.1 : ℝ)).mul (hd _)).mul (hd _)).mul (hd _)).add ih
      |>.congr_deriv ?_
    rw [dsL_cons, qev_append]
    simp only [dsM, qev_cons, qev_nil, Pi.mul_apply]
    ring

theorem pdx_qev (L : List Mono) {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    pdx t₁ a b (qev (Phi t₁ a b h) L) (t, x) = Vf t₁ a b h (t, x) * qev (Phi t₁ a b h) (dsL L) (t, x) :=
  pdx_eq hab (sm_qev ht hab hh L) hq (hasDeriv_qev ht hab hh L hq)

end smooth

/-! ## Time derivatives -/

/-- `ζ = −h_x φ_2` (l.60). -/
def Zf (t₁ a b : ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := -(Pf t₁ a b h q * Phi t₁ a b h 2 q)

section time
variable (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h)
  (heq : ∀ q ∈ rect t₁ a b, pdt t₁ a b h q = -(Vf t₁ a b h q * Phi t₁ a b h 2 q))
include ht hab hh heq

theorem pdt_P {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    pdt t₁ a b (Pf t₁ a b h) (t, x) = -(Pf t₁ a b h (t, x) * Kf t₁ a b h (t, x) * Vf t₁ a b h (t, x) ^ 2 *
      Phi t₁ a b h 2 (t, x) + Vf t₁ a b h (t, x) ^ 2 * Phi t₁ a b h 3 (t, x)) := by
  have hV := sm_V ht hab hh
  have h2 := sm_Phi ht hab hh 2
  have hsm : Sm t₁ a b (fun q => -(Vf t₁ a b h q * Phi t₁ a b h 2 q)) := (hV.mul h2).neg
  conv_lhs => rw [Pf]
  rw [pdt_pdx hh ht hab hq, pdx_congr' (fun q hq => heq q hq) hq,
    pdx_eq hab hsm hq ((hx_of hV hq).mul (hx_of h2 hq)).neg, pdx_V ht hab hh hq, pdx_Phi 2 hq]
  ring

theorem pdt_P_eqOn : EqOn (pdt t₁ a b (Pf t₁ a b h)) (fun q => -(Pf t₁ a b h q * Kf t₁ a b h q *
    Vf t₁ a b h q ^ 2 * Phi t₁ a b h 2 q + Vf t₁ a b h q ^ 2 * Phi t₁ a b h 3 q)) (rect t₁ a b) := by
  intro q hq; obtain ⟨s, y⟩ := q; exact pdt_P ht hab hh heq hq

theorem pdt_W {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    pdt t₁ a b (Wf t₁ a b h) (t, x) = Wf t₁ a b h (t, x) ^ 3 * Pf t₁ a b h (t, x) *
      (Pf t₁ a b h (t, x) * Kf t₁ a b h (t, x) * Vf t₁ a b h (t, x) ^ 2 * Phi t₁ a b h 2 (t, x) +
        Vf t₁ a b h (t, x) ^ 2 * Phi t₁ a b h 3 (t, x)) := by
  have hP := sm_P ht hab hh
  have d1 := (((hasDerivWithinAt_const t (Icc 0 t₁) (1 : ℝ)).add ((ht_of hP hq).pow 2)).sqrt
    (one_add_sq_pos (Pf t₁ a b h (t, x))).ne').inv (Vf_pos (t, x)).ne'
  rw [pdt_eq ht (sm_W ht hab hh) hq d1, pdt_P ht hab hh heq hq]
  have hv := Vf_pos (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
  have hv' := hv.ne'
  simp only [Wf, Vf, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hv' ⊢
  field_simp
  ring

/-- **Step 1, `j = 0`** (l.60): `∂_t κ = −φ_4 − κ² φ_2 + ζ φ_1`. -/
theorem pdt_K {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    pdt t₁ a b (Kf t₁ a b h) (t, x) = -Phi t₁ a b h 4 (t, x) +
      qev (Phi t₁ a b h) (Qs 0) (t, x) + Zf t₁ a b h (t, x) * Phi t₁ a b h 1 (t, x) := by
  have hP := sm_P ht hab hh
  have hPx := hP.pdx ht hab
  have hW := sm_W ht hab hh
  have hV := sm_V ht hab hh
  have hK := sm_K ht hab hh
  have h2 := sm_Phi ht hab hh 2
  have h3 := sm_Phi ht hab hh 3
  -- `∂_t P_x = ∂_x ∂_t P`
  have hsm : Sm t₁ a b (fun q => -(Pf t₁ a b h q * Kf t₁ a b h q * Vf t₁ a b h q ^ 2 * Phi t₁ a b h 2 q +
      Vf t₁ a b h q ^ 2 * Phi t₁ a b h 3 q)) := ((((hP.mul hK).mul (hV.pow 2)).mul h2).add ((hV.pow 2).mul h3)).neg
  have hPt : pdt t₁ a b (pdx t₁ a b (Pf t₁ a b h)) (t, x) =
      -((pdx t₁ a b (Pf t₁ a b h) (t, x) * Kf t₁ a b h (t, x) + Pf t₁ a b h (t, x) * pdx t₁ a b (Kf t₁ a b h) (t, x)) *
          Vf t₁ a b h (t, x) ^ 2 * Phi t₁ a b h 2 (t, x) +
        Pf t₁ a b h (t, x) * Kf t₁ a b h (t, x) * (2 * Vf t₁ a b h (t, x) * pdx t₁ a b (Vf t₁ a b h) (t, x)) *
          Phi t₁ a b h 2 (t, x) +
        Pf t₁ a b h (t, x) * Kf t₁ a b h (t, x) * Vf t₁ a b h (t, x) ^ 2 * pdx t₁ a b (Phi t₁ a b h 2) (t, x) +
        (2 * Vf t₁ a b h (t, x) * pdx t₁ a b (Vf t₁ a b h) (t, x) * Phi t₁ a b h 3 (t, x) +
          Vf t₁ a b h (t, x) ^ 2 * pdx t₁ a b (Phi t₁ a b h 3) (t, x))) := by
    rw [pdt_pdx hP ht hab hq, pdx_congr' (pdt_P_eqOn ht hab hh heq) hq]
    rw [pdx_eq hab hsm hq (((((hx_of hP hq).mul (hx_of hK hq)).mul ((hx_of hV hq).pow 2)).mul (hx_of h2 hq)).add
      (((hx_of hV hq).pow 2).mul (hx_of h3 hq))).neg]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have d1 := (ht_of hPx hq).mul ((ht_of hW hq).pow 3)
  have eK : Kf t₁ a b h = fun q => pdx t₁ a b (Pf t₁ a b h) q * Wf t₁ a b h q ^ 3 := rfl
  rw [eK, pdt_eq ht (eK ▸ hK) hq d1, hPt, pdt_W ht hab hh heq hq, pdx_P hq,
    show pdx t₁ a b (Kf t₁ a b h) (t, x) = pdx t₁ a b (Phi t₁ a b h 0) (t, x) from rfl,
    pdx_Phi 0 hq, pdx_V ht hab hh hq, pdx_Phi 2 hq, pdx_Phi 3 hq]
  simp only [Qs, qev_cons, qev_nil, Zf, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have eWV := Wf_mul_Vf (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
  have eV2 := Vf_sq (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
  set P := Pf t₁ a b h (t, x)
  set V := Vf t₁ a b h (t, x)
  set W := Wf t₁ a b h (t, x)
  set K := Kf t₁ a b h (t, x)
  set F1 := Phi t₁ a b h 1 (t, x)
  set F2 := Phi t₁ a b h 2 (t, x)
  set F3 := Phi t₁ a b h 3 (t, x)
  set F4 := Phi t₁ a b h 4 (t, x)
  have hK0 : Phi t₁ a b h 0 (t, x) = K := rfl
  simp only [hK0]
  push_cast
  linear_combination (-F1*F2*P*V^2*W^2 - F1*F2*P*V*W - F1*F2*P + 3*F2*K^2*P^2*V^4*W^4 + 3*F2*K^2*P^2*V^3*W^3 +
    F2*K^2*P^2*V^2*W^2 + F2*K^2*P^2*V*W + F2*K^2*P^2 - F2*K^2*V^4*W^2 - F2*K^2*V^3*W - F2*K^2*V^2 +
    3*F3*K*P*V^4*W^4 + 3*F3*K*P*V^3*W^3 - F4*V^2*W^2 - F4*V*W - F4) * eWV + (-F2*K^2) * eV2

/-- **Step 1** (l.60–62): `∂_t φ_j = −φ_{j+4} + Q_j + ζ φ_{j+1}` on the rectangle, every `j`. -/
theorem pdt_Phi (j : ℕ) : ∀ {t x : ℝ}, (t, x) ∈ rect t₁ a b →
    pdt t₁ a b (Phi t₁ a b h j) (t, x) = -Phi t₁ a b h (j + 4) (t, x) +
      qev (Phi t₁ a b h) (Qs j) (t, x) + Zf t₁ a b h (t, x) * Phi t₁ a b h (j + 1) (t, x) := by
  induction j with
  | zero => intro t x hq; exact pdt_K ht hab hh heq hq
  | succ j ih =>
    intro t x hq
    have hW := sm_W ht hab hh
    have hPj := sm_Phi ht hab hh j
    have hPjx := hPj.pdx ht hab
    have hP := sm_P ht hab hh
    have hZ : Sm t₁ a b (Zf t₁ a b h) := (hP.mul (sm_Phi ht hab hh 2)).neg
    have hE : Sm t₁ a b (fun q => -Phi t₁ a b h (j + 4) q + qev (Phi t₁ a b h) (Qs j) q +
        Zf t₁ a b h q * Phi t₁ a b h (j + 1) q) :=
      (((sm_Phi ht hab hh _).neg.add (sm_qev ht hab hh _)).add (hZ.mul (sm_Phi ht hab hh _)))
    -- `∂_t ∂_x φ_j = ∂_x ∂_t φ_j`
    have hX : pdt t₁ a b (pdx t₁ a b (Phi t₁ a b h j)) (t, x) =
        -(Vf t₁ a b h (t, x) * Phi t₁ a b h (j + 5) (t, x)) +
          Vf t₁ a b h (t, x) * qev (Phi t₁ a b h) (dsL (Qs j)) (t, x) +
          (-(pdx t₁ a b (Pf t₁ a b h) (t, x) * Phi t₁ a b h 2 (t, x) +
              Pf t₁ a b h (t, x) * pdx t₁ a b (Phi t₁ a b h 2) (t, x)) * Phi t₁ a b h (j + 1) (t, x) +
            Zf t₁ a b h (t, x) * (Vf t₁ a b h (t, x) * Phi t₁ a b h (j + 2) (t, x))) := by
      have hEq : EqOn (pdt t₁ a b (Phi t₁ a b h j)) (fun q => -Phi t₁ a b h (j + 4) q +
          qev (Phi t₁ a b h) (Qs j) q + Zf t₁ a b h q * Phi t₁ a b h (j + 1) q) (rect t₁ a b) := by
        intro q hq'; obtain ⟨s, y⟩ := q; exact ih hq'
      rw [pdt_pdx hPj ht hab hq, pdx_congr' hEq hq]
      have hdZ : HasDerivWithinAt (fun y => Zf t₁ a b h (t, y))
          (-(pdx t₁ a b (Pf t₁ a b h) (t, x) * Phi t₁ a b h 2 (t, x) +
            Pf t₁ a b h (t, x) * pdx t₁ a b (Phi t₁ a b h 2) (t, x))) (Icc a b) x :=
        ((hx_of hP hq).mul (hx_of (sm_Phi ht hab hh 2) hq)).neg
      have hd1 := hx_of (sm_Phi ht hab hh (j + 4)) hq
      have hd2 := hx_of (sm_Phi ht hab hh (j + 1)) hq
      rw [pdx_Phi (j + 4) hq] at hd1
      rw [pdx_Phi (j + 1) hq] at hd2
      rw [pdx_eq hab hE hq ((hd1.neg.add (hasDeriv_qev ht hab hh (Qs j) hq)).add (hdZ.mul hd2))]
    have d1 := (ht_of hW hq).mul (ht_of hPjx hq)
    have eP : Phi t₁ a b h (j + 1) = fun q => Wf t₁ a b h q * pdx t₁ a b (Phi t₁ a b h j) q := rfl
    rw [eP, pdt_eq ht (eP ▸ sm_Phi ht hab hh (j + 1)) hq d1, hX, pdt_W ht hab hh heq hq,
      pdx_P hq, pdx_Phi 2 hq, pdx_Phi j hq]
    simp only [Qs, qev_append, qev_cons, qev_nil, Zf]
    have eWV := Wf_mul_Vf (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
    have eV2 := Vf_sq (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
    set P := Pf t₁ a b h (t, x)
    set V := Vf t₁ a b h (t, x)
    set W := Wf t₁ a b h (t, x)
    set K := Kf t₁ a b h (t, x)
    set F2 := Phi t₁ a b h 2 (t, x)
    set F3 := Phi t₁ a b h 3 (t, x)
    set Fa := Phi t₁ a b h (j + 1) (t, x)
    set Fb := Phi t₁ a b h (j + 2) (t, x)
    set Fc := Phi t₁ a b h (j + 5) (t, x)
    set Qp := qev (Phi t₁ a b h) (dsL (Qs j)) (t, x)
    have hK0 : Phi t₁ a b h 0 (t, x) = K := rfl
    simp only [hK0]
    push_cast
    linear_combination (F2*Fa*K*P^2*V^2*W^2 + F2*Fa*K*P^2*V*W + F2*Fa*K*P^2 - F2*Fa*K*V^2 - F2*Fb*P +
      F3*Fa*P*V^2*W^2 + F3*Fa*P*V*W - Fc + Qp) * eWV + (-F2*Fa*K) * eV2

end time

end CWFlow.Hairclip.P3
