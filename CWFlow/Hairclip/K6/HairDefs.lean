import CWFlow.Hairclip.K6.HairWeight
import CWFlow.Hairclip.GraphOpFrenet

/-!
# K6: the hair-clip data of the level-0 pieces `T₁`, `T₂` (explicit definitions)

Text: `ei_lemma_v4c_v44.tex:63` (`L₁ = −∂⁴ − k²∂² − (7km + q/4)∂ + e₀`, `e₀ = −8m² − (5/2)kp`), `:38–40` (`ζ`, `W`).

* `mu1Hair S x`: the Gårding function `μ₁(x)` of `step3nl_v4c/agent_int/v2/int_garding.py` (`mu1 = forms(a2, a1, a0)`,
  `a2 = −k²`, `a1 = −(7km + q/4)`, `a0 = −8m² − (5/2)kp`, derivatives along the profile ODE
  `k′ = m, m′ = p/4, p′ = −kq, q′ = 1 + kp`), in the weight `W = e^{−ψ}` with `P_j = ψ^{(j)}` (`HairWeight.lean`).
  The certified bound `μ₁ ≥ MU1` on `[10.25, 60]` is the field `NumK6.Garding.MU1`.
* On the inner ramp `IR = [10.25, 16.25]`: `ζ = zP := S₇((x − 10.25)/6)` (`zeta_eq_zP`), with polynomial derivatives
  `zP1..zP4`; `G₁ = Wζζ′`, `G₂ = Wζζ″`, `G₃ = Wζζ‴`, `K = Wk²ζζ′` and their derivatives in closed form
  (`K6/tools/gjets.py`; each closed form is checked in Lean by `HairT2.lean`, `C1J` lemmas);
  `AzHair`, `BzHair` are `A_z`, `B_z` of `step3nl_v4c/agent_coup/verify_identity.py` for `cc = 7km + q/4`
  (`run_coup.py:56–66`, "inner ramp (x in [10.25,16.25], weight W, cut zeta, 7km)").
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

open CWFlow.Hairclip.Step3

/-! ### `T₁` coefficients -/

/-- `a₂ = −k²`. -/
def a2H (S : Shrinker) (x : ℝ) : ℝ := -(S.k x ^ 2)
/-- `a₂′ = −2km`. -/
def a2H' (S : Shrinker) (x : ℝ) : ℝ := -(2 * S.k x * S.m x)
/-- `a₂″ = −2m² − kp/2`. -/
def a2H'' (S : Shrinker) (x : ℝ) : ℝ := -(2 * S.m x ^ 2 + S.k x * S.p x / 2)
/-- `cc = 7km + q/4`, the first-order coefficient of `−L₁` (`ei:63`). -/
def ccH (S : Shrinker) (x : ℝ) : ℝ := 7 * S.k x * S.m x + S.q x / 4
/-- `a₁ = −(7km + q/4)`. -/
def a1H (S : Shrinker) (x : ℝ) : ℝ := -ccH S x
/-- `a₁′ = −(7m² + 2kp + 1/4)`. -/
def a1H' (S : Shrinker) (x : ℝ) : ℝ := -(7 * S.m x ^ 2 + 2 * S.k x * S.p x + 1 / 4)
/-- `e₀ = −8m² − (5/2)kp` (`ei:63`). -/
def e0H (S : Shrinker) (x : ℝ) : ℝ := -8 * S.m x ^ 2 - 5 / 2 * (S.k x * S.p x)

/-- `L₁v = −v⁗ − k²v″ − (7km + q/4)v′ + e₀v` at `x`, from the jet values (`ei:63`). -/
def L1Hair (S : Shrinker) (x v0 v1 v2 v4 : ℝ) : ℝ :=
  -v4 + a2H S x * v2 + a1H S x * v1 + e0H S x * v0

/-- **`μ₁(x)`** of `int_garding.py` (`forms(a2, a1, a0)` at the profile and the `E_I` weight). -/
def mu1Hair (S : Shrinker) (x : ℝ) : ℝ :=
  mu1Form (dpsi x) (psiP2 x) (psiP3 x) (psiP4 x) (a2H S x) (a2H' S x) (a2H'' S x) (a1H S x) (a1H' S x) (e0H S x)

/-! ### The cutoff on the inner ramp -/

/-- `t = (x − 10.25)/6`. -/
def tIR (x : ℝ) : ℝ := (x - xIR0) / 6
/-- `ζ` on IR as a polynomial: `S₇((x − 10.25)/6)`. -/
def zP (x : ℝ) : ℝ := smooth7Poly (tIR x)
def zP1 (x : ℝ) : ℝ := s7p1 (tIR x) / 6
def zP2 (x : ℝ) : ℝ := s7p2 (tIR x) / 36
def zP3 (x : ℝ) : ℝ := s7p3 (tIR x) / 216
def zP4 (x : ℝ) : ℝ := s7p4 (tIR x) / 1296

/-! ### `G_j`, `K` and their derivatives (`K6/tools/gjets.py`) -/

def G1H (x : ℝ) : ℝ := wW x * zP x * zP1 x
def G1H' (x : ℝ) : ℝ := wW x * (-dpsi x * zP x * zP1 x + zP x * zP2 x + zP1 x ^ 2)
def G1H'' (x : ℝ) : ℝ := wW x * (dpsi x ^ 2 * zP x * zP1 x - 2 * dpsi x * zP x * zP2 x - 2 * dpsi x * zP1 x ^ 2
  - psiP2 x * zP x * zP1 x + zP x * zP3 x + 3 * zP1 x * zP2 x)
def G1H''' (x : ℝ) : ℝ := wW x * (-dpsi x ^ 3 * zP x * zP1 x + 3 * dpsi x ^ 2 * zP x * zP2 x
  + 3 * dpsi x ^ 2 * zP1 x ^ 2 + 3 * dpsi x * psiP2 x * zP x * zP1 x - 3 * dpsi x * zP x * zP3 x
  - 9 * dpsi x * zP1 x * zP2 x - 3 * psiP2 x * zP x * zP2 x - 3 * psiP2 x * zP1 x ^ 2 - psiP3 x * zP x * zP1 x
  + zP x * zP4 x + 4 * zP1 x * zP3 x + 3 * zP2 x ^ 2)
def G2H (x : ℝ) : ℝ := wW x * zP x * zP2 x
def G2H' (x : ℝ) : ℝ := wW x * (-dpsi x * zP x * zP2 x + zP x * zP3 x + zP1 x * zP2 x)
def G2H'' (x : ℝ) : ℝ := wW x * (dpsi x ^ 2 * zP x * zP2 x - 2 * dpsi x * zP x * zP3 x - 2 * dpsi x * zP1 x * zP2 x
  - psiP2 x * zP x * zP2 x + zP x * zP4 x + 2 * zP1 x * zP3 x + zP2 x ^ 2)
def G3H (x : ℝ) : ℝ := wW x * zP x * zP3 x
def G3H' (x : ℝ) : ℝ := wW x * (-dpsi x * zP x * zP3 x + zP x * zP4 x + zP1 x * zP3 x)
def KH (S : Shrinker) (x : ℝ) : ℝ := wW x * S.k x ^ 2 * zP x * zP1 x
def KH' (S : Shrinker) (x : ℝ) : ℝ :=
  wW x * S.k x * (-dpsi x * S.k x * zP x * zP1 x + S.k x * zP x * zP2 x + S.k x * zP1 x ^ 2
    + 2 * S.m x * zP x * zP1 x)

/-- **`A_z(x)`** on IR (`verify_identity.py:11`; `a_f = sup_IR (A_z/ρ)₊`, `run_coup.py:65`). -/
def AzHair (S : Shrinker) (x : ℝ) : ℝ :=
  AzForm (G1H''' x) (G2H'' x) (G3H' x) (wW x * zP x * zP4 x) (KH' S x) (wW x) (zP x) (zP1 x) (zP2 x) (S.k x)
    (ccH S x)

/-- **`B_z(x)`** on IR (`verify_identity.py:12`; `b_f = sup_IR (B_z/ρ)₊`, `run_coup.py:66`). -/
def BzHair (x : ℝ) : ℝ := BzForm (G1H' x) (G2H x)

/-- The commutator `[L₁, ζ]g` on IR at `x` (`ei:63`, `T₂ = −[L₁, ζ]g`), with `ζ^{(j)} = zP_j`. -/
def commHair (S : Shrinker) (x g0 g1 g2 g3 : ℝ) : ℝ :=
  commL1 (zP1 x) (zP2 x) (zP3 x) (zP4 x) (S.k x) (ccH S x) g0 g1 g2 g3

/-! ### Sanity: `ζ = zP` on IR -/

theorem zeta_eq_zP {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) : zeta x = zP x := by
  have h1 : (10.25 : ℝ) ≤ x := by have := hx.1; norm_num [xIR0] at this; linarith
  have h2 : x ≤ (16.25 : ℝ) := by have := hx.2; norm_num [xIR1] at this; linarith
  rw [zeta_IR ⟨h1, h2⟩, ← smooth7_symm, smooth7_of_mem]
  · unfold zP tIR xIR0; congr 1; ring
  · constructor <;> linarith

end CWFlow.Hairclip.K6
