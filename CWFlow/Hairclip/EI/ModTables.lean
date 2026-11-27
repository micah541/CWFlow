import CWFlow.Hairclip.EI.ModCalc

/-!
# WP-21b, part 2: closed forms of the `T₁₂` table derivatives and the pointwise `T₈–T₁₂` identity

`ei_lemma_v4c_v44.tex:65–71`: `ζ(aA₁(u) + bB₁(u))′ = ζ(aA₁(u₀) + bB₁(u₀))′ + T₈ + T₉ + T₁₂` with
`T₈ = a[qv′ + (q′ − 1)v] + b[cos θ v′ − k sin θ v]`, `T₉ = −ζ′(aQ_u + bC_u)g`,
`T₁₂ = a[(δQ v)′ + ζ(E_A w)′] + b[(δC v)′ + ζ(E_B w)′]` (`v = ζg`, `g = w′`, `q′ = 1 + kp`).

The closed forms `DdQc … DEBc` are the totals of `EIS/Defs.lean` `DdQ … DEB` (`c2_t3d.py:62–66`) written out; the
identity `mod_identity` is a rational identity in 16 real variables. Both were found and checked in sympy first
(`writeup/lean_wp/WP21b/tools/sym_mod_identity.py`, residuals 0, `logs/sym_mod_identity.log`); Lean checks them with
`field_simp; ring` under the explicit hypotheses `1 − kU ≠ 0`, `1 − ku₀ ≠ 0`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-! ### Closed forms -/

/-- `(δQ)′` written out. -/
def DdQc (k m p q U U1 : ℝ) : ℝ :=
  q * U * m / (1 - k * U) ^ 2 + k * U * (1 + k * p) / (1 - k * U) + q * k * U1 / (1 - k * U) ^ 2

/-- `(δC)′` written out (`c = cos θ`, `s = sin θ`). -/
def DdCc (k m c s U U1 : ℝ) : ℝ :=
  c * U * m / (1 - k * U) ^ 2 + k * U * (-(k * s)) / (1 - k * U) + c * k * U1 / (1 - k * U) ^ 2

/-- `E_A′` written out (`A = 1 − kU`, `B = 1 − k u₀`). -/
def DEAc (a1 a2 k m p q U U1 us : ℝ) : ℝ :=
  q * k * a2 / ((1 - k * U) * (1 - k * us)) + a1 * k * (1 + k * p) / ((1 - k * U) * (1 - k * us))
    + a1 * q * ((1 - k * U) * (1 - k * us) + k * U * (1 - k * us) + k * us * (1 - k * U))
        / ((1 - k * U) ^ 2 * (1 - k * us) ^ 2) * m
    + a1 * q * k ^ 2 * U1 / ((1 - k * U) ^ 2 * (1 - k * us)) + a1 * q * k ^ 2 * a1 / ((1 - k * U) * (1 - k * us) ^ 2)

/-- `E_B′` written out. -/
def DEBc (a1 a2 k m c s U U1 us : ℝ) : ℝ :=
  c * k * a2 / ((1 - k * U) * (1 - k * us)) + a1 * k * (-(k * s)) / ((1 - k * U) * (1 - k * us))
    + a1 * c * ((1 - k * U) * (1 - k * us) + k * U * (1 - k * us) + k * us * (1 - k * U))
        / ((1 - k * U) ^ 2 * (1 - k * us) ^ 2) * m
    + a1 * c * k ^ 2 * U1 / ((1 - k * U) ^ 2 * (1 - k * us)) + a1 * c * k ^ 2 * a1 / ((1 - k * U) * (1 - k * us) ^ 2)

theorem DdQ_eq {k m p q U U1 : ℝ} (hA : 1 - k * U ≠ 0) : DdQ k m p q U U1 = DdQc k m p q U U1 := by
  have h1 : HasDerivAt (fun t => dQf t q U) _ k :=
    (((hasDerivAt_id' k).const_mul q).mul_const U).div (((hasDerivAt_id' k).mul_const U).const_sub 1) hA
  have h2 : HasDerivAt (fun t => dQf k t U) _ q :=
    (((hasDerivAt_id' q).mul_const k).mul_const U).div_const _
  have h3 : HasDerivAt (fun t => dQf k q t) _ U :=
    ((hasDerivAt_id' U).const_mul (q * k)).div (((hasDerivAt_id' U).const_mul k).const_sub 1) hA
  unfold DdQ DdQc
  rw [h1.deriv, h2.deriv, h3.deriv]
  field_simp
  ring

theorem DdC_eq {k m c s U U1 : ℝ} (hA : 1 - k * U ≠ 0) : DdC k m c s U U1 = DdCc k m c s U U1 := by
  have h1 : HasDerivAt (fun t => dCf t c U) _ k :=
    (((hasDerivAt_id' k).const_mul c).mul_const U).div (((hasDerivAt_id' k).mul_const U).const_sub 1) hA
  have h2 : HasDerivAt (fun t => dCf k t U) _ c :=
    (((hasDerivAt_id' c).mul_const k).mul_const U).div_const _
  have h3 : HasDerivAt (fun t => dCf k c t) _ U :=
    ((hasDerivAt_id' U).const_mul (c * k)).div (((hasDerivAt_id' U).const_mul k).const_sub 1) hA
  unfold DdC DdCc
  rw [h1.deriv, h2.deriv, h3.deriv]
  field_simp
  ring

theorem DEA_eq {a1 a2 k m p q U U1 us : ℝ} (hA : 1 - k * U ≠ 0) (hB : 1 - k * us ≠ 0) :
    DEA a1 a2 k m p q U U1 us = DEAc a1 a2 k m p q U U1 us := by
  have hAB : (1 - k * U) * (1 - k * us) ≠ 0 := mul_ne_zero hA hB
  have h1 : HasDerivAt (fun t => EAf t q k U us) _ a1 :=
    (((hasDerivAt_id' a1).mul_const q).mul_const k).div_const _
  have h2 : HasDerivAt (fun t => EAf a1 t k U us) _ q :=
    (((hasDerivAt_id' q).const_mul a1).mul_const k).div_const _
  have h3 : HasDerivAt (fun t => EAf a1 q t U us) _ k :=
    ((hasDerivAt_id' k).const_mul (a1 * q)).div
      ((((hasDerivAt_id' k).mul_const U).const_sub 1).mul (((hasDerivAt_id' k).mul_const us).const_sub 1)) hAB
  have h4 : HasDerivAt (fun t => EAf a1 q k t us) _ U :=
    (hasDerivAt_const U (a1 * q * k)).div
      ((((hasDerivAt_id' U).const_mul k).const_sub 1).mul_const (1 - k * us)) hAB
  have h5 : HasDerivAt (fun t => EAf a1 q k U t) _ us :=
    (hasDerivAt_const us (a1 * q * k)).div
      ((((hasDerivAt_id' us).const_mul k).const_sub 1).const_mul (1 - k * U)) hAB
  unfold DEA DEAc
  rw [h1.deriv, h2.deriv, h3.deriv, h4.deriv, h5.deriv]
  field_simp
  ring

theorem DEB_eq {a1 a2 k m c s U U1 us : ℝ} (hA : 1 - k * U ≠ 0) (hB : 1 - k * us ≠ 0) :
    DEB a1 a2 k m c s U U1 us = DEBc a1 a2 k m c s U U1 us := by
  have hAB : (1 - k * U) * (1 - k * us) ≠ 0 := mul_ne_zero hA hB
  have h1 : HasDerivAt (fun t => EBf t c k U us) _ a1 :=
    (((hasDerivAt_id' a1).mul_const k).mul_const c).div_const _
  have h2 : HasDerivAt (fun t => EBf a1 t k U us) _ c :=
    ((hasDerivAt_id' c).const_mul (a1 * k)).div_const _
  have h3 : HasDerivAt (fun t => EBf a1 c t U us) _ k :=
    (((hasDerivAt_id' k).const_mul a1).mul_const c).div
      ((((hasDerivAt_id' k).mul_const U).const_sub 1).mul (((hasDerivAt_id' k).mul_const us).const_sub 1)) hAB
  have h4 : HasDerivAt (fun t => EBf a1 c k t us) _ U :=
    (hasDerivAt_const U (a1 * k * c)).div
      ((((hasDerivAt_id' U).const_mul k).const_sub 1).mul_const (1 - k * us)) hAB
  have h5 : HasDerivAt (fun t => EBf a1 c k U t) _ us :=
    (hasDerivAt_const us (a1 * k * c)).div
      ((((hasDerivAt_id' us).const_mul k).const_sub 1).const_mul (1 - k * U)) hAB
  unfold DEB DEBc
  rw [h1.deriv, h2.deriv, h3.deriv, h4.deriv, h5.deriv]
  field_simp
  ring

/-! ### The pointwise identity -/

/-- `T₈` at a point (`v = ζg`, `v′ = ζ′g + ζg′`, `q′ = 1 + kp`). -/
def T8f (a b q k p c s v v1 : ℝ) : ℝ := a * (q * v1 + ((1 + k * p) - 1) * v) + b * (c * v1 - k * s * v)

/-- `T₉` at a point: `−ζ′(aQ_u + bC_u)g`. -/
def T9f (a b q c al z1 g : ℝ) : ℝ := -(z1 * (a * (q / al) + b * (c / al)) * g)

/-- **`ζ(A₁(u) − A₁(u₀))′, ζ(B₁(u) − B₁(u₀))′` split into `T₈ + T₉ + T₁₂`** (`ei:65–71`). Variables: `z, z1 = ζ, ζ′`;
the profile `k, m, p, q, c, s`; `u, a1, a2 = u₀, u₀′, u₀″`; `w0, w1, w2 = w, w′, w″`. -/
theorem mod_identity (z z1 k m p q c s u a1 a2 w0 w1 w2 a b : ℝ) (hA : 1 - k * (u + w0) ≠ 0)
    (hB : 1 - k * u ≠ 0) :
    z * (a * (A1d k m p q (u + w0) (a1 + w1) (a2 + w2) - A1d k m p q u a1 a2)
        + b * (B1d k m c s (u + w0) (a1 + w1) (a2 + w2) - B1d k m c s u a1 a2))
      = T8f a b q k p c s (z * w1) (z1 * w1 + z * w2) + T9f a b q c (1 - k * (u + w0)) z1 w1
        + (a * (DdQc k m p q (u + w0) (a1 + w1) * (z * w1) + dQf k q (u + w0) * (z1 * w1 + z * w2)
              + z * DEAc a1 a2 k m p q (u + w0) (a1 + w1) u * w0 + EAf a1 q k (u + w0) u * (z * w1))
          + b * (DdCc k m c s (u + w0) (a1 + w1) * (z * w1) + dCf k c (u + w0) * (z1 * w1 + z * w2)
              + z * DEBc a1 a2 k m c s (u + w0) (a1 + w1) u * w0 + EBf a1 c k (u + w0) u * (z * w1))) := by
  unfold A1d B1d T8f T9f DdQc DdCc DEAc DEBc dQf dCf EAf EBf
  field_simp
  ring

end CWFlow.Hairclip.EIMod
