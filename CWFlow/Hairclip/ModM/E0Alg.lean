import CWFlow.Hairclip.ModM.E0Num

/-!
# Unit M (M3b): the E0 lemma as real algebra (three lemmas, each its own heartbeat budget)

All quantities are real numbers; the state facts are hypotheses (discharged in `E0Mod2.lean`).

* `alg_beta`: the `β`-part `−β⟨g₀,w̃⟩ − 2αβ⟨χĥ₂,w̃⟩` minus the `E`-loop `(a,b)` lead, from the lead-exact row;
* `alg_lead`: the `(a, b)` part: `Q₁ + loop` lead by `Q_full`, box excess, `(a,b) − y`, `α²` remainders, `w`-parts;
* `alg_final`: substitution of `|(a,b)| ≤ AB`, `|β| ≤ BT`, `|d| ≤ D_d` and the closed facts `g_*` into `rhsE0mod`.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

theorem mul4_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : x * y ≤ X * Y :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem abs_mul_le2 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem cs2' (p1 p2 y1 y2 : ℝ) :
    |p1 * y1 + p2 * y2| ≤ Real.sqrt (p1 ^ 2 + p2 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2) := cs2 p1 p2 y1 y2

theorem sqrt2_le' {x y X Y K : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hK : 0 ≤ K) (h : X ^ 2 + Y ^ 2 ≤ K ^ 2) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ K := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hK, ?_⟩
  have := sq_le_sq' (by linarith [abs_le.mp hx]) (abs_le.mp hx).2
  have := sq_le_sq' (by linarith [abs_le.mp hy]) (abs_le.mp hy).2
  linarith

/-- `|a u + b u'| ≤ |(a,b)|·s·α` for `|u| ≤ e α`, `|u'| ≤ e' α`, `e² + e'² ≤ s²`. -/
theorem pair_le {a b u u' e e' s al : ℝ} (hal : 0 ≤ al) (hs : 0 ≤ s) (hu : |u| ≤ e * al) (hu' : |u'| ≤ e' * al)
    (hq : e * e + e' * e' ≤ s * s) : |a * u + b * u'| ≤ Real.sqrt (a ^ 2 + b ^ 2) * (s * al) := by
  refine (cs2 a b u u').trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact sqrt2_le' hu hu' (mul_nonneg hs hal) (by nlinarith [sq_nonneg al])

/-- **The `β` part.** -/
theorem alg_beta {α a b β al A q0 h0w l0 l1 l2 la H20 H21 isc u00 u01 u10 u11 u02 u12 e20 e21 e22 RB bt : ℝ}
    (hal : al = |α|) (hA0 : 0 ≤ A) (hq0 : |q0| ≤ e02C.N3P * A) (hOFFD : |H20 * l0 + H21 * l1| ≤ e02C.OFFD * A)
    (hrk : -(l2 * q0) ≤ 1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3) * A ^ 2)
    (hisc0 : 0 ≤ isc) (hisc1 : isc ≤ modC.kIshi) (hla : |la| ≤ modC.mI2 * (al * A))
    (hR : |β - (H20 * l0 + H21 * l1 + isc * l2) - la + (H20 * (a * u00 + b * u10 + β * e20)
        + H21 * (a * u01 + b * u11 + β * e21) + isc * (a * u02 + b * u12 + β * e22))| ≤ RB)
    (hm20 : |H20| ≤ modC.Hm20) (hm21 : |H21| ≤ modC.Hm21)
    (hu00 : |u00| ≤ modC.e1_0 * al) (hu10 : |u10| ≤ modC.e2_0 * al)
    (hu01 : |u01| ≤ modC.e1_1 * al) (hu11 : |u11| ≤ modC.e2_1 * al)
    (he20 : |e20| ≤ modC.e3_0 * al) (he21 : |e21| ≤ modC.e3_1 * al) (he22 : |e22| ≤ 2 * al * modC.h2chi)
    (hh0w : |h0w| ≤ e02C.NH2R * A) (hbt : |β| ≤ bt) :
    -β * q0 - 2 * α * β * h0w - isc * (a * u02 + b * u12) * q0
      ≤ (e02C.N3P * e02C.OFFD + modC.kIshi * (1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3))) * A ^ 2
        + modC.mI2 * e02C.N3P * (al * A ^ 2) + RB * (e02C.N3P * A)
        + al * (e02C.H12AB * Real.sqrt (a ^ 2 + b ^ 2) + e02C.H12B * bt) * A + al * bt * e02C.HOB * A := by
  have hal0 : 0 ≤ al := hal ▸ abs_nonneg α
  set sn := Real.sqrt (a ^ 2 + b ^ 2)
  have sn0 : 0 ≤ sn := Real.sqrt_nonneg _
  have bt0 : 0 ≤ bt := (abs_nonneg _).trans hbt
  have hN : (0 : ℝ) ≤ e02C.N3P := by norm_num [e02C]
  -- x1..x4
  have x1 := mul4_le (abs_neg (H20 * l0 + H21 * l1) ▸ hOFFD) hq0
  have hK : 0 ≤ 1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3) * A ^ 2 := by
    have : (0 : ℝ) ≤ e02C.EPS1 * e02C.N3E2 + e02C.XU3 := by norm_num [e02C]
    positivity
  have x2 : isc * (-(l2 * q0)) ≤ modC.kIshi * (1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3) * A ^ 2) :=
    (mul_le_mul_of_nonneg_left hrk hisc0).trans (mul_le_mul_of_nonneg_right hisc1 hK)
  have x3 := mul4_le (abs_neg la ▸ hla) hq0
  set Rp := β - (H20 * l0 + H21 * l1 + isc * l2) - la + (H20 * (a * u00 + b * u10 + β * e20)
        + H21 * (a * u01 + b * u11 + β * e21) + isc * (a * u02 + b * u12 + β * e22)) with hRp
  have x4 := mul4_le (abs_neg Rp ▸ hR) hq0
  -- x5
  have p0 := pair_le (a := a) (b := b) hal0 modArith_hair.sAB0_n hu00 hu10 modArith_hair.sAB0_sq
  have p1 := pair_le (a := a) (b := b) hal0 modArith_hair.sAB1_n hu01 hu11 modArith_hair.sAB1_sq
  have bb0 : |β * e20| ≤ bt * (modC.e3_0 * al) := by rw [abs_mul]; exact mul_le_mul hbt he20 (abs_nonneg _) bt0
  have bb1 : |β * e21| ≤ bt * (modC.e3_1 * al) := by rw [abs_mul]; exact mul_le_mul hbt he21 (abs_nonneg _) bt0
  have r0 : |a * u00 + b * u10 + β * e20| ≤ sn * (modC.sAB0 * al) + bt * (modC.e3_0 * al) :=
    (abs_add_le _ _).trans (add_le_add p0 bb0)
  have r1 : |a * u01 + b * u11 + β * e21| ≤ sn * (modC.sAB1 * al) + bt * (modC.e3_1 * al) :=
    (abs_add_le _ _).trans (add_le_add p1 bb1)
  have s0 := abs_mul_le2 hm20 r0
  have s1 := abs_mul_le2 hm21 r1
  have s01 : |H20 * (a * u00 + b * u10 + β * e20) + H21 * (a * u01 + b * u11 + β * e21)|
      ≤ modC.Hm20 * (sn * (modC.sAB0 * al) + bt * (modC.e3_0 * al))
        + modC.Hm21 * (sn * (modC.sAB1 * al) + bt * (modC.e3_1 * al)) := (abs_add_le _ _).trans (add_le_add s0 s1)
  have x5 := mul4_le s01 hq0
  have g1 := g_H12AB; have g2 := g_H12B
  have y5 : (modC.Hm20 * (sn * (modC.sAB0 * al) + bt * (modC.e3_0 * al))
        + modC.Hm21 * (sn * (modC.sAB1 * al) + bt * (modC.e3_1 * al))) * (e02C.N3P * A)
      ≤ al * (e02C.H12AB * sn + e02C.H12B * bt) * A := by
    have e : (modC.Hm20 * (sn * (modC.sAB0 * al) + bt * (modC.e3_0 * al))
        + modC.Hm21 * (sn * (modC.sAB1 * al) + bt * (modC.e3_1 * al))) * (e02C.N3P * A)
        = (e02C.N3P * (modC.Hm20 * modC.sAB0 + modC.Hm21 * modC.sAB1) * sn
          + e02C.N3P * (modC.Hm20 * modC.e3_0 + modC.Hm21 * modC.e3_1) * bt) * (al * A) := by ring
    rw [e]
    have aA := mul_nonneg hal0 hA0
    have k1 := mul_le_mul_of_nonneg_right g1 sn0
    have k2 := mul_le_mul_of_nonneg_right g2 bt0
    have := mul_le_mul_of_nonneg_right (add_le_add k1 k2) aA
    linarith only [this]
  -- x6
  have b22 : |β * e22| ≤ bt * (2 * al * modC.h2chi) := by rw [abs_mul]; exact mul_le_mul hbt he22 (abs_nonneg _) bt0
  have ib : |isc * (β * e22)| ≤ modC.kIshi * (bt * (2 * al * modC.h2chi)) := by
    rw [abs_mul, abs_of_nonneg hisc0]; exact mul_le_mul hisc1 b22 (abs_nonneg _) (hisc0.trans hisc1)
  have x6a := mul4_le ib hq0
  have x6b : |2 * α * β * h0w| ≤ 2 * al * bt * (e02C.NH2R * A) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have := mul_le_mul hbt hh0w (abs_nonneg _) bt0
    have e : 2 * |α| * |β| * |h0w| = 2 * |α| * (|β| * |h0w|) := by ring
    rw [e]; rw [← hal]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * al)
    linarith only [this]
  have g3 := g_HOB
  have y6 : modC.kIshi * (bt * (2 * al * modC.h2chi)) * (e02C.N3P * A) + 2 * al * bt * (e02C.NH2R * A)
      ≤ al * bt * e02C.HOB * A := by
    have e : modC.kIshi * (bt * (2 * al * modC.h2chi)) * (e02C.N3P * A) + 2 * al * bt * (e02C.NH2R * A)
        = (2 * e02C.NH2R + e02C.N3P * modC.kIshi * (2 * modC.h2chi)) * (al * bt * A) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right g3 (mul_nonneg (mul_nonneg hal0 bt0) hA0)
    linarith only [this]
  have hx6b := neg_le_of_abs_le x6b
  have eq : -β * q0 - 2 * α * β * h0w - isc * (a * u02 + b * u12) * q0
      = -(H20 * l0 + H21 * l1) * q0 + isc * (-(l2 * q0)) + -la * q0 + -Rp * q0
        + (H20 * (a * u00 + b * u10 + β * e20) + H21 * (a * u01 + b * u11 + β * e21)) * q0
        + isc * (β * e22) * q0 - 2 * α * β * h0w := by rw [hRp]; ring
  rw [eq]
  have e3 : modC.mI2 * (al * A) * (e02C.N3P * A) = modC.mI2 * e02C.N3P * (al * A ^ 2) := by ring
  have e1 : e02C.OFFD * A * (e02C.N3P * A) = e02C.N3P * e02C.OFFD * A ^ 2 := by ring
  have e2 : modC.kIshi * (1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3) * A ^ 2)
      = modC.kIshi * (1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3)) * A ^ 2 := by ring
  linarith only [x1, x2, x3, x4, x5, y5, x6a, y6, hx6b, e1, e2, e3]

/-- `|(p + q, r + t)| ≤ |(p, r)| + |(q, t)|`. -/
theorem norm2_add' (p q r t : ℝ) :
    Real.sqrt ((p + q) ^ 2 + (r + t) ^ 2) ≤ Real.sqrt (p ^ 2 + r ^ 2) + Real.sqrt (q ^ 2 + t ^ 2) := by
  have h1 := Real.sqrt_nonneg (p ^ 2 + r ^ 2)
  have h2 := Real.sqrt_nonneg (q ^ 2 + t ^ 2)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have c := cs2 p r q t
  have s1 := Real.sq_sqrt (show 0 ≤ p ^ 2 + r ^ 2 by positivity)
  have s2 := Real.sq_sqrt (show 0 ≤ q ^ 2 + t ^ 2 by positivity)
  have : p * q + r * t ≤ Real.sqrt (p ^ 2 + r ^ 2) * Real.sqrt (q ^ 2 + t ^ 2) := (le_abs_self _).trans c
  nlinarith only [this, s1, s2, h1, h2]

/-- **The `(a, b)` part** (lead by `Q_full`, excess, `d`, `α²` remainders, `w`-parts). -/
theorem alg_lead {α a b al A q0 gAG gBG rAG rBG dAG dBG isc gA3 gB3 rA3 rB3 u02 u12 y1 y2 c13' c23' W1X : ℝ}
    (hal : al = |α|) (hA0 : 0 ≤ A) (halE : al ≤ 0.00025) (hq0 : |q0| ≤ e02C.N3P * A)
    (hisc0 : 0 ≤ isc) (hisc1 : isc ≤ modC.kIshi)
    (eu02 : u02 = α * gA3 - rA3) (eu12 : u12 = -(α * gB3) - rB3)
    (hQ8 : |-(y1 * gAG) + y2 * gBG + c13' * y1 * q0 + c23' * y2 * q0| ≤ modC.Qfull * A ^ 2)
    (hex13 : |isc * gA3 - c13'| ≤ modC.ex13) (hex23 : |isc * -gB3 - c23'| ≤ modC.ex23)
    (hYn : Real.sqrt (y1 ^ 2 + y2 ^ 2) ≤ modC.Ylead * A)
    (hgabn : |-(a - y1) * gAG + (b - y2) * gBG| ≤ e02C.GABN * Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2) * A)
    (hgA3 : |gA3| ≤ modC.e13m) (hgB3 : |gB3| ≤ modC.e23m)
    (hrA3 : |rA3| ≤ e02C.RA2 * al ^ 2 * modC.nf3) (hrB3 : |rB3| ≤ e02C.RB2 * al ^ 2 * modC.nf3)
    (hrAG : |rAG| ≤ e02C.RA2 * al ^ 2 * A) (hrBG : |rBG| ≤ e02C.RB2 * al ^ 2 * A)
    (hdAB : |a * dAG + b * dBG|
      ≤ Real.sqrt (a ^ 2 + b ^ 2) * ((1 + e02C.CA0 + e02C.CB0) * A + (e02C.CA1 + e02C.CB1) * W1X) * A) :
    isc * (a * u02 + b * u12) * q0 + a * (-α * gAG + 1 * rAG + 1 * dAG) + b * (α * gBG + 1 * rBG + 1 * dBG)
      ≤ al * (modC.Qfull * A ^ 2) + al * (modC.exn * (modC.Ylead * A)) * (e02C.N3P * A)
        + al * Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2) * (e02C.GABN + e02C.LOOPC) * A
        + modC.kIshi * rnP * e02C.N3P * modC.Ylead * (al ^ 2 * A ^ 2)
        + Real.sqrt (a ^ 2 + b ^ 2) * (al ^ 2 * (e02C.RA2 + e02C.RB2)) * A
        + Real.sqrt (a ^ 2 + b ^ 2) * ((1 + e02C.CA0 + e02C.CB0) * A + (e02C.CA1 + e02C.CB1) * W1X) * A := by
  have hal0 : 0 ≤ al := hal ▸ abs_nonneg α
  have hα : |α| ≤ al := hal ▸ le_rfl
  set sn := Real.sqrt (a ^ 2 + b ^ 2)
  set dn := Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2)
  set yn := Real.sqrt (y1 ^ 2 + y2 ^ 2)
  have sn0 : 0 ≤ sn := Real.sqrt_nonneg _
  have dn0 : 0 ≤ dn := Real.sqrt_nonneg _
  have yn0 : 0 ≤ yn := Real.sqrt_nonneg _
  have hsyd : sn ≤ yn + dn := by
    have := norm2_add' y1 (a - y1) y2 (b - y2)
    rwa [show y1 + (a - y1) = a by ring, show y2 + (b - y2) = b by ring] at this
  have ha : |a| ≤ sn := Real.abs_le_sqrt (by nlinarith only [sq_nonneg b])
  have hb : |b| ≤ sn := Real.abs_le_sqrt (by nlinarith only [sq_nonneg a])
  have hN : (0 : ℝ) ≤ e02C.N3P := by norm_num [e02C]
  have hk : (0 : ℝ) ≤ modC.kIshi := hisc0.trans hisc1
  -- L1
  have L1 := mul4_le hα hQ8
  -- L2
  have hexn : Real.sqrt ((isc * gA3 - c13') ^ 2 + (isc * -gB3 - c23') ^ 2) ≤ modC.exn :=
    sqrt2_le' hex13 hex23 modArith_hair.exn_n (by nlinarith only [modArith_hair.exn_sq])
  have c2 : |(isc * gA3 - c13') * y1 + (isc * -gB3 - c23') * y2| ≤ modC.exn * (modC.Ylead * A) :=
    (cs2 _ _ y1 y2).trans (mul_le_mul hexn hYn yn0 modArith_hair.exn_n)
  have L2 := mul4_le (abs_mul_le2 hα c2) hq0
  -- L3
  have L3 := mul4_le hα hgabn
  -- L4
  have hen : Real.sqrt (gA3 ^ 2 + (-gB3) ^ 2) ≤ modC.en :=
    sqrt2_le' (Y := modC.e23m) hgA3 (by simpa using hgB3) modArith_hair.en_n
      (by rw [sq, sq, sq]; exact modArith_hair.en_sq)
  have c4 : |isc * (gA3 * (a - y1) + -gB3 * (b - y2))| ≤ modC.kIshi * (modC.en * dn) := by
    rw [abs_mul, abs_of_nonneg hisc0]
    exact mul_le_mul hisc1 ((cs2 _ _ _ _).trans (mul_le_mul_of_nonneg_right hen dn0)) (abs_nonneg _) hk
  have L4 := mul4_le (abs_mul_le2 hα c4) hq0
  -- L5
  have nf0 : (0 : ℝ) ≤ modC.nf3 := by norm_num [modC]
  have c5 : |a * rA3 + b * rB3| ≤ sn * (rnP * al ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul ha hrA3 (abs_nonneg _) sn0
    have := mul_le_mul hb hrB3 (abs_nonneg _) sn0
    unfold rnP; nlinarith only [this, ‹|a| * |rA3| ≤ sn * (e02C.RA2 * al ^ 2 * modC.nf3)›]
  have c5' : |isc * (a * rA3 + b * rB3)| ≤ modC.kIshi * (sn * (rnP * al ^ 2)) := by
    rw [abs_mul, abs_of_nonneg hisc0]; exact mul_le_mul hisc1 c5 (abs_nonneg _) hk
  have L5 := mul4_le (abs_neg (isc * (a * rA3 + b * rB3)) ▸ c5') hq0
  have rn0 : (0 : ℝ) ≤ rnP := by norm_num [rnP, modC, e02C]
  have L5' : modC.kIshi * (sn * (rnP * al ^ 2)) * (e02C.N3P * A)
      ≤ modC.kIshi * rnP * e02C.N3P * modC.Ylead * (al ^ 2 * A ^ 2)
        + modC.kIshi * rnP * e02C.N3P * al ^ 2 * dn * A := by
    have k : 0 ≤ modC.kIshi * rnP * e02C.N3P * al ^ 2 * A := by positivity
    have := mul_le_mul_of_nonneg_left (hsyd.trans (add_le_add hYn le_rfl)) k
    linarith only [this]
  -- L6, L7
  have c6 : |a * rAG + b * rBG| ≤ sn * (al ^ 2 * (e02C.RA2 + e02C.RB2)) * A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul ha hrAG (abs_nonneg _) sn0
    have := mul_le_mul hb hrBG (abs_nonneg _) sn0
    nlinarith only [this, ‹|a| * |rAG| ≤ sn * (e02C.RA2 * al ^ 2 * A)›]
  have L6 := (le_abs_self _).trans c6
  have L7 := (le_abs_self _).trans hdAB
  -- the loop constant
  have gL := g_LOOPC
  have L345 : al * (e02C.GABN * dn * A) + al * (modC.kIshi * (modC.en * dn)) * (e02C.N3P * A)
      + modC.kIshi * rnP * e02C.N3P * al ^ 2 * dn * A ≤ al * dn * (e02C.GABN + e02C.LOOPC) * A := by
    have e : al * (e02C.GABN * dn * A) + al * (modC.kIshi * (modC.en * dn)) * (e02C.N3P * A)
        + modC.kIshi * rnP * e02C.N3P * al ^ 2 * dn * A
        = (e02C.GABN + e02C.N3P * modC.kIshi * (modC.en + al * rnP)) * (al * dn * A) := by ring
    rw [e]
    have q : e02C.N3P * modC.kIshi * (modC.en + al * rnP) ≤ e02C.LOOPC := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right halE rn0) (mul_nonneg hN hk)
      nlinarith only [this, gL]
    have := mul_le_mul_of_nonneg_right (add_le_add_left q e02C.GABN) (mul_nonneg (mul_nonneg hal0 dn0) hA0)
    linarith only [this]
  have eq : isc * (a * u02 + b * u12) * q0 + a * (-α * gAG + 1 * rAG + 1 * dAG) + b * (α * gBG + 1 * rBG + 1 * dBG)
      = α * (-(y1 * gAG) + y2 * gBG + c13' * y1 * q0 + c23' * y2 * q0)
        + α * ((isc * gA3 - c13') * y1 + (isc * -gB3 - c23') * y2) * q0
        + α * (-(a - y1) * gAG + (b - y2) * gBG) + α * (isc * (gA3 * (a - y1) + -gB3 * (b - y2))) * q0
        + -(isc * (a * rA3 + b * rB3)) * q0 + (a * rAG + b * rBG) + (a * dAG + b * dBG) := by
    rw [eu02, eu12]; ring
  rw [eq]
  linarith only [L1, L2, L3, L4, L5, L5', L6, L7, L345]

/-- **The final substitution** into the right side of `E0_mod` (closed facts `g_*`, `step_E0`). -/
theorem alg_final {al A Fn sn dn ABx BTx BTs Qs ABs W1X : ℝ}
    (hal0 : 0 ≤ al) (halE : al ≤ 0.00025) (hA0 : 0 ≤ A) (hFn0 : 0 ≤ Fn) (hQs : 0 ≤ Qs) (hW1X : 0 ≤ W1X)
    (hsn0 : 0 ≤ sn) (hdn0 : 0 ≤ dn)
    (hsn : sn ≤ ABx + eiC.PHIAB * Fn)
    (hdn : dn ≤ (e02C.DAB + eiC.CAB0_dlead + eiC.MAB * al) * A + eiC.QAB * Qs + ABs + eiC.PHIAB * Fn)
    (hBTx : BTx = (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * A + eiC.QB * Qs + BTs) :
    ((e02C.N3P * e02C.OFFD + modC.kIshi * (1 / 2 * (e02C.EPS1 * e02C.N3E2 + e02C.XU3))) * A ^ 2
        + modC.mI2 * e02C.N3P * (al * A ^ 2)
        + (eiC.BETA0_dlead * A + eiC.QB * Qs + BTs + eiC.BETAF * Fn) * (e02C.N3P * A)
        + al * (e02C.H12AB * sn + e02C.H12B * (BTx + eiC.BETAF * Fn)) * A
        + al * (BTx + eiC.BETAF * Fn) * e02C.HOB * A)
      + (al * (modC.Qfull * A ^ 2) + al * (modC.exn * (modC.Ylead * A)) * (e02C.N3P * A)
        + al * dn * (e02C.GABN + e02C.LOOPC) * A
        + modC.kIshi * rnP * e02C.N3P * modC.Ylead * (al ^ 2 * A ^ 2)
        + sn * (al ^ 2 * (e02C.RA2 + e02C.RB2)) * A
        + sn * ((1 + e02C.CA0 + e02C.CB0) * A + (e02C.CA1 + e02C.CB1) * W1X) * A)
      + Fn * A
    ≤ (e02C.PI3 + (e02C.MODA - e02C.C_DR_CORE) * al) * A ^ 2 + e02C.f572 * Fn * A
        + e02C.b752 * eiC.QB * Qs * A
        + (e02C.N3P * BTs * A
          + (ABx + eiC.PHIAB * Fn) * ((1 + e02C.CA0 + e02C.CB0) * A ^ 2 + (e02C.CA1 + e02C.CB1) * A * W1X)
          + al * (e02C.GABN + e02C.LOOPC) * (eiC.QAB * Qs + ABs) * A
          + ABx * al ^ 2 * (e02C.RA2 + e02C.RB2) * A
          + al * e02C.HOB * (eiC.BETA1 * al * A + eiC.QB * Qs + BTs) * A
          + al * (e02C.H12AB * ABx + e02C.H12B * BTx) * A) := by
  have hGL : (0 : ℝ) ≤ e02C.GABN + e02C.LOOPC := by norm_num [e02C]
  have hRR : (0 : ℝ) ≤ e02C.RA2 + e02C.RB2 := by norm_num [e02C]
  have hH3 : (0 : ℝ) ≤ (1 + e02C.CA0 + e02C.CB0) * A + (e02C.CA1 + e02C.CB1) * W1X := by
    have : (0 : ℝ) ≤ 1 + e02C.CA0 + e02C.CB0 := by norm_num [e02C]
    have : (0 : ℝ) ≤ e02C.CA1 + e02C.CB1 := by norm_num [e02C]
    positivity
  have hH12 : (0 : ℝ) ≤ e02C.H12AB := by norm_num [e02C]
  have f1 := mul_le_mul_of_nonneg_left hdn (mul_nonneg (mul_nonneg hal0 hGL) hA0)
  have f2 := mul_le_mul_of_nonneg_right hsn (mul_nonneg (mul_nonneg (sq_nonneg al) hRR) hA0)
  have f3 := mul_le_mul_of_nonneg_right hsn (mul_nonneg hH3 hA0)
  have f4 := mul_le_mul_of_nonneg_left hsn (mul_nonneg (mul_nonneg hal0 hH12) hA0)
  -- A² budget
  have st := step_E0 g_c0 g_c1 hal0 halE
  have gp := g_PI3
  have GA2 := mul_le_mul_of_nonneg_right (show Pi3TR + (c0R + e02C.C_DR_CORE - e02C.MODA + c1R * al) * al ≤ e02C.PI3
    by linarith only [st, gp]) (sq_nonneg A)
  unfold Pi3TR c0R c1R at GA2
  -- F_n budget
  have gf := g_FNEED
  have hX : (0 : ℝ) ≤ (e02C.GABN + e02C.LOOPC) * eiC.PHIAB + e02C.HOB * eiC.BETAF
      + (e02C.H12AB * eiC.PHIAB + e02C.H12B * eiC.BETAF) := by norm_num [e02C, eiC]
  have hY : (0 : ℝ) ≤ (e02C.RA2 + e02C.RB2) * eiC.PHIAB := by norm_num [e02C, eiC]
  have q1 := mul_le_mul_of_nonneg_left halE hX
  have q2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hal0 halE 2) hY
  have GF := mul_le_mul_of_nonneg_right (show 1 + e02C.N3P * eiC.BETAF
      + al * ((e02C.GABN + e02C.LOOPC) * eiC.PHIAB + e02C.HOB * eiC.BETAF
        + (e02C.H12AB * eiC.PHIAB + e02C.H12B * eiC.BETAF)) + al ^ 2 * ((e02C.RA2 + e02C.RB2) * eiC.PHIAB)
      ≤ e02C.f572 by linarith only [gf, q1, q2]) (mul_nonneg hFn0 hA0)
  -- Q budget
  have gb := g_b752
  have hQB : (0 : ℝ) ≤ eiC.QB := by norm_num [eiC]
  have GQ := mul_le_mul_of_nonneg_right gb (mul_nonneg (mul_nonneg hQB hQs) hA0)
  subst hBTx
  linarith only [f1, f2, f3, f4, GA2, GF, GQ]

/-- info: 'CWFlow.Hairclip.ModM.alg_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alg_beta

/-- info: 'CWFlow.Hairclip.ModM.alg_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alg_lead

/-- info: 'CWFlow.Hairclip.ModM.alg_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alg_final

end CWFlow.Hairclip.ModM
