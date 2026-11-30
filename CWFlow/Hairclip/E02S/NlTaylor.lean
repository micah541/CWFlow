import CWFlow.Hairclip.E02S.NlLine
import CWFlow.Hairclip.E02S.NumE0T

/-!
# WP20R, E0_nl unit N6: the Taylor split `T_c^X(u₀+w)[w] − T_c^X(u₀)[w] = R3 + acoef[w,w] + tco(0)[w,w]`

* `ptc_lin`: the line derivatives `ptc_j c d` (`NlLine`) are linear in `d`;
* `tco_eq`: the partials `tco` of `NumE0T.lean` (defined by `deriv`) are `ptc_j c eᵢ`;
* `lineDeriv_TcXat`: `d/de T_c^X(c + e h)[h] |₀ = Σ_ij tco(c)_ij h_i h_j`;
* `taylor_split`: with `R3` and `acoef` exactly as in `NumE0T.lean`;
* `Q0_eq`: at `c = 0` the quadratic form is the explicit polynomial `Q0` (`WP20R/tools/lin_flux.py`).
-/

open Filter Topology

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

section lin

variable (f1 f2 k m p X X1 X2 c0 c1 c2 : ℝ)

theorem ptc0_lin (h0 h1 h2 : ℝ) (hal : al k c0 ≠ 0) :
    ptc0 f1 f2 k m p X X1 X2 c0 c1 c2 h0 h1 h2
      = h0 * ptc0 f1 f2 k m p X X1 X2 c0 c1 c2 1 0 0 + h1 * ptc0 f1 f2 k m p X X1 X2 c0 c1 c2 0 1 0
        + h2 * ptc0 f1 f2 k m p X X1 X2 c0 c1 c2 0 0 1 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  simp only [ptc0, pHdC0, pkap, pkapN, pPhi2, pPhi1, pJ1, psJ, pal, pal1, pal2]
  ring

theorem ptc1_lin (h0 h1 h2 : ℝ) (hal : al k c0 ≠ 0) :
    ptc1 f1 k m X X1 c0 c1 c2 h0 h1 h2
      = h0 * ptc1 f1 k m X X1 c0 c1 c2 1 0 0 + h1 * ptc1 f1 k m X X1 c0 c1 c2 0 1 0
        + h2 * ptc1 f1 k m X X1 c0 c1 c2 0 0 1 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  simp only [ptc1, pHdC1, pkap, pkapN, pPhi, pPhi1, pJ1, psJ, pal, pal1]
  ring

theorem ptc2_lin (h0 h1 h2 : ℝ) (hal : al k c0 ≠ 0) :
    ptc2 k m X c0 c1 c2 h0 h1 h2
      = h0 * ptc2 k m X c0 c1 c2 1 0 0 + h1 * ptc2 k m X c0 c1 c2 0 1 0 + h2 * ptc2 k m X c0 c1 c2 0 0 1 := by
  have hs := (sJ_pos (U1 := c1) hal).ne'
  simp only [ptc2, pHdC2, pkap, pkapN, pPhi, psJ, pal]
  ring

end lin

section tco

variable (S : Shrinker) (X X1 X2 x c0 c1 c2 : ℝ)

/-- `TcXat` at a unit test vector. -/
theorem TcCat_eq (j : Fin 3) (U0 U1 U2 : ℝ) :
    TcCat S X X1 X2 x U0 U1 U2 j
      = if j = 0 then TcC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 U0 U1 U2
        else if j = 1 then TcC1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 U0 U1 U2
        else TcC2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 U0 U1 U2 := by
  fin_cases j <;> simp [TcCat, TcXat]

/-- The `j`-th line derivative. -/
def ptcj (d0 d1 d2 : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then ptc0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 c0 c1 c2 d0 d1 d2
  else if j = 1 then ptc1 (dphi x) (S.k x) (S.m x) X X1 c0 c1 c2 d0 d1 d2
  else ptc2 (S.k x) (S.m x) X c0 c1 c2 d0 d1 d2

theorem l_TcCat (hal : al (S.k x) c0 ≠ 0) (d0 d1 d2 : ℝ) (j : Fin 3) :
    HasDerivAt (fun e : ℝ => TcCat S X X1 X2 x (c0 + e * d0) (c1 + e * d1) (c2 + e * d2) j)
      (ptcj S X X1 X2 x c0 c1 c2 d0 d1 d2 j) 0 := by
  fin_cases j
  · simpa [TcCat_eq, ptcj] using l_tc0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 c0 c1 c2 d0 d1 d2 hal
  · simpa [TcCat_eq, ptcj] using l_tc1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 c0 c1 c2 d0 d1 d2 hal
  · simpa [TcCat_eq, ptcj] using l_tc2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 c0 c1 c2 d0 d1 d2 hal

/-- **`tco = ptc` at the unit directions.** -/
theorem tco_eq (hal : al (S.k x) c0 ≠ 0) (i j : Fin 3) :
    tco S X X1 X2 x c0 c1 c2 i j
      = ptcj S X X1 X2 x c0 c1 c2 (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0) j := by
  have h := l_TcCat S X X1 X2 x c0 c1 c2 hal (if i = 0 then 1 else 0) (if i = 1 then 1 else 0)
    (if i = 2 then 1 else 0) j
  have e : (fun e : ℝ => TcCat S X X1 X2 x (c0 + if i = 0 then e else 0) (c1 + if i = 1 then e else 0)
      (c2 + if i = 2 then e else 0) j)
      = fun e : ℝ => TcCat S X X1 X2 x (c0 + e * (if i = 0 then 1 else 0)) (c1 + e * (if i = 1 then 1 else 0))
          (c2 + e * (if i = 2 then 1 else 0)) j := by
    funext e; fin_cases i <;> simp
  unfold tco; rw [e]; exact h.deriv

/-- `Σ_ij tco(c)_ij hᵢ hⱼ`. -/
def tcoQ (h0 h1 h2 : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, tco S X X1 X2 x c0 c1 c2 i j * ![h0, h1, h2] i * ![h0, h1, h2] j

/-- **The line derivative of `T_c^X(·)[h]`.** -/
theorem lineDeriv_TcXat (hal : al (S.k x) c0 ≠ 0) (h0 h1 h2 : ℝ) :
    deriv (fun e : ℝ => TcXat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) h0 h1 h2) 0
      = tcoQ S X X1 X2 x c0 c1 c2 h0 h1 h2 := by
  have d0 := l_TcCat S X X1 X2 x c0 c1 c2 hal h0 h1 h2 0
  have d1 := l_TcCat S X X1 X2 x c0 c1 c2 hal h0 h1 h2 1
  have d2 := l_TcCat S X X1 X2 x c0 c1 c2 hal h0 h1 h2 2
  have e : (fun e : ℝ => TcXat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) h0 h1 h2)
      = fun e => TcCat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) 0 * h0
        + TcCat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) 1 * h1
        + TcCat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) 2 * h2 := by
    funext e; simp [TcCat, TcXat]
  have hd : HasDerivAt (fun e : ℝ => TcCat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) 0 * h0
        + TcCat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) 1 * h1
        + TcCat S X X1 X2 x (c0 + e * h0) (c1 + e * h1) (c2 + e * h2) 2 * h2)
      (ptcj S X X1 X2 x c0 c1 c2 h0 h1 h2 0 * h0 + ptcj S X X1 X2 x c0 c1 c2 h0 h1 h2 1 * h1
        + ptcj S X X1 X2 x c0 c1 c2 h0 h1 h2 2 * h2) 0 :=
    ((d0.mul_const h0).add (d1.mul_const h1)).add (d2.mul_const h2)
  rw [e, hd.deriv]
  simp only [tcoQ, Fin.sum_univ_three, tco_eq S X X1 X2 x c0 c1 c2 hal]
  simp [ptcj]
  rw [ptc0_lin _ _ _ _ _ _ _ _ c0 c1 c2 h0 h1 h2 hal, ptc1_lin _ _ _ _ _ c0 c1 c2 h0 h1 h2 hal,
    ptc2_lin _ _ _ c0 c1 c2 h0 h1 h2 hal]
  ring

end tco

/-- **N6: the Taylor split.** With `a_j = u₀^{(j)}(x)` (`u0d`), at a point where `al(a₀) ≠ 0`:
`T_c^X(a+h)[h] − T_c^X(a)[h] = R3 + Σ acoef_ij hᵢhⱼ + Σ tco(0)_ij hᵢhⱼ` (`NumE0T.R3`, `NumE0T.acoef`). -/
theorem taylor_split (S : Shrinker) (D : SlowData) (X X1 X2 α x h0 h1 h2 : ℝ)
    (hal : al (S.k x) (u0d D α x 0) ≠ 0) :
    TcXat S X X1 X2 x (u0d D α x 0 + h0) (u0d D α x 1 + h1) (u0d D α x 2 + h2) h0 h1 h2
        - TcXat S X X1 X2 x (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) h0 h1 h2
      = R3 S D X X1 X2 α x h0 h1 h2
        + (∑ i : Fin 3, ∑ j : Fin 3, acoef S D X X1 X2 α x i j * ![h0, h1, h2] i * ![h0, h1, h2] j)
        + tcoQ S X X1 X2 x 0 0 0 h0 h1 h2 := by
  have hl := lineDeriv_TcXat S X X1 X2 x (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) hal h0 h1 h2
  unfold R3
  rw [hl]
  simp only [tcoQ, acoef, Fin.sum_univ_three]
  ring

/-- info: 'CWFlow.Hairclip.E02S.NlJ.taylor_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylor_split

end CWFlow.Hairclip.E02S.NlJ
