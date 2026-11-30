import CWFlow.Hairclip.ModM.NlPairQRB

/-!
# Unit M6b, part 1: the pointwise Lagrange identity for the linear part (`Σ dC_iΨ w⁽ⁱ⁾ = wΛ + B_lin′`)

Records: `writeup/lean_wp/UNITM_M6/`. For functions `g₀ … g₄` (later `g_i = dC_iΨ`) and `w`, the bilinear
concomitant

  `B_lin = g₁w + (g₂w′ − g₂′w) + (g₃w″ − g₃′w′ + g₃″w) + (g₄w‴ − g₄′w″ + g₄″w′ − g₄‴w)`

has derivative `Σᵢ gᵢw⁽ⁱ⁾ − w·Σᵢ(−1)ⁱgᵢ⁽ⁱ⁾` at every `x` where `gᵢ` has `i` derivatives and `w` has four
(`lagrange_pt`); with `gᵢ = dC_iΨ` the second sum is `Lam` (`lam_eq_sum`). `ibp_sym.py`: `Y₀Lin = w₀Λ + D_x(B_lin)`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- `f⁽ʲ⁾`. -/
local notation f "⁽" j "⁾" => iteratedDeriv j f

/-- The bilinear concomitant of `Σᵢ gᵢ w⁽ⁱ⁾` (orders `≤ 4`). -/
def Blin (g1 g2 g3 g4 w : ℝ → ℝ) (y : ℝ) : ℝ :=
  g1 y * w y
    + (g2 y * (w⁽1⁾) y - (g2⁽1⁾) y * w y)
    + (g3 y * (w⁽2⁾) y - (g3⁽1⁾) y * (w⁽1⁾) y + (g3⁽2⁾) y * w y)
    + (g4 y * (w⁽3⁾) y - (g4⁽1⁾) y * (w⁽2⁾) y + (g4⁽2⁾) y * (w⁽1⁾) y - (g4⁽3⁾) y * w y)

/-- `HasDerivAt (f⁽ʲ⁾) (f⁽ʲ⁺¹⁾ x) x` for `j < n`. -/
def DerivUpTo (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∀ j < n, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x

theorem DerivUpTo.at {f : ℝ → ℝ} {n : ℕ} {x : ℝ} (h : DerivUpTo f n x) (j : ℕ) (hj : j < n) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := h j hj

theorem DerivUpTo.at0 {f : ℝ → ℝ} {n : ℕ} {x : ℝ} (h : DerivUpTo f n x) (hn : 0 < n) :
    HasDerivAt f (iteratedDeriv 1 f x) x := by
  simpa using h 0 hn

/-- **The pointwise Lagrange identity.** -/
theorem lagrange_pt {g0 g1 g2 g3 g4 w : ℝ → ℝ} {x : ℝ} (h1 : DerivUpTo g1 1 x) (h2 : DerivUpTo g2 2 x)
    (h3 : DerivUpTo g3 3 x) (h4 : DerivUpTo g4 4 x) (hw : DerivUpTo w 4 x) :
    HasDerivAt (Blin g1 g2 g3 g4 w)
      (g0 x * w x + g1 x * (w⁽1⁾) x + g2 x * (w⁽2⁾) x + g3 x * (w⁽3⁾) x + g4 x * (w⁽4⁾) x
        - w x * (g0 x - (g1⁽1⁾) x + (g2⁽2⁾) x - (g3⁽3⁾) x + (g4⁽4⁾) x)) x := by
  have w0 := hw.at0 (by norm_num)
  have w1 := hw.at 1 (by norm_num)
  have w2 := hw.at 2 (by norm_num)
  have w3 := hw.at 3 (by norm_num)
  have a10 := h1.at0 (by norm_num)
  have a20 := h2.at0 (by norm_num)
  have a21 := h2.at 1 (by norm_num)
  have a30 := h3.at0 (by norm_num)
  have a31 := h3.at 1 (by norm_num)
  have a32 := h3.at 2 (by norm_num)
  have a40 := h4.at0 (by norm_num)
  have a41 := h4.at 1 (by norm_num)
  have a42 := h4.at 2 (by norm_num)
  have a43 := h4.at 3 (by norm_num)
  have T := ((a10.mul w0).add ((a20.mul w1).sub (a21.mul w0))).add
    (((a30.mul w2).sub (a31.mul w1)).add (a32.mul w0)) |>.add
    ((((a40.mul w3).sub (a41.mul w2)).add (a42.mul w1)).sub (a43.mul w0))
  refine T.congr_deriv ?_
  ring

/-- `Lam` as the sum `Σ_{i≤4} (−1)ⁱ (dC_iΨ)⁽ⁱ⁾`, written out. -/
theorem lam_eq_sum (S : Shrinker) (D : SlowData) (Ψ : ℝ → ℝ) (α x : ℝ) :
    Lam S D Ψ α x = (fun y => dCf S D 0 α y * Ψ y) x
      - ((fun y => dCf S D 1 α y * Ψ y)⁽1⁾) x + ((fun y => dCf S D 2 α y * Ψ y)⁽2⁾) x
      - ((fun y => dCf S D 3 α y * Ψ y)⁽3⁾) x + ((fun y => dCf S D 4 α y * Ψ y)⁽4⁾) x := by
  unfold Lam
  simp only [Fin.sum_univ_five]
  norm_num
  ring

/-- **The linear part, pointwise** (`gᵢ = dC_iΨ`): `Σᵢ dC_iΨ w⁽ⁱ⁾ = wΛ + B_lin′`. -/
theorem lin_ibp_pt (S : Shrinker) (D : SlowData) (Ψ : ℝ → ℝ) (α : ℝ) {w : ℝ → ℝ} {x : ℝ}
    (h1 : DerivUpTo (fun y => dCf S D 1 α y * Ψ y) 1 x) (h2 : DerivUpTo (fun y => dCf S D 2 α y * Ψ y) 2 x)
    (h3 : DerivUpTo (fun y => dCf S D 3 α y * Ψ y) 3 x) (h4 : DerivUpTo (fun y => dCf S D 4 α y * Ψ y) 4 x)
    (hw : DerivUpTo w 4 x) :
    HasDerivAt (Blin (fun y => dCf S D 1 α y * Ψ y) (fun y => dCf S D 2 α y * Ψ y) (fun y => dCf S D 3 α y * Ψ y)
        (fun y => dCf S D 4 α y * Ψ y) w)
      ((dCf S D 0 α x * Ψ x) * w x + (dCf S D 1 α x * Ψ x) * (w⁽1⁾) x + (dCf S D 2 α x * Ψ x) * (w⁽2⁾) x
        + (dCf S D 3 α x * Ψ x) * (w⁽3⁾) x + (dCf S D 4 α x * Ψ x) * (w⁽4⁾) x - w x * Lam S D Ψ α x) x := by
  rw [lam_eq_sum]
  exact lagrange_pt (g0 := fun y => dCf S D 0 α y * Ψ y) h1 h2 h3 h4 hw

/-- info: 'CWFlow.Hairclip.ModM.lin_ibp_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lin_ibp_pt

end CWFlow.Hairclip.ModM
