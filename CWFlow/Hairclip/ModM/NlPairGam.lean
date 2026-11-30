import CWFlow.Hairclip.ModM.NlPairFinal2

/-!
# Unit M6b, step 7 (last part): `NlIntGam` (the strip integrability of `γ^j_kl`), and `NlPair` from
`NumNl₀ + F3Reg + NumE0T + tip box`; `ModHyp2` (RM3 F-3: `ModHyp` with `nl` replaced by `NumNl₀ + F3Reg`)

Records: `writeup/lean_wp/UNITM_M6b/`. Each `γ^j_kl(x)` is a mixed partial at `z = 0` of `Q₀, Q₁, Q₂`, and these equal
`Φ(P(x), z)` on the jet box with `Φ` jointly `C^∞` (`Φ₀`: `F` on the jet vector; `Φ₁`, `Φ₂`: the representatives
`G1`, `G2` of M6c with the profile `P(x)` as a free parameter) and `P` continuous. Parametric mixed partials of a
jointly `C^∞` function are `C^∞` in the parameter (`par_deriv_pt`, `pd2_cd`), so `γ^j_kl` is continuous on the strip.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S BDf

section gen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Parametric iterated derivatives of a `C^∞` function are `C^∞` (at one point). -/
theorem par_deriv_pt {F : V × ℝ → ℝ} {p : V × ℝ} (hF : ContDiffAt ℝ ∞ F p) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun q : V × ℝ => iteratedDeriv j (fun t => F (q.1, t)) q.2) p := by
  induction j generalizing p with
  | zero => simpa using hF
  | succ j ih =>
    have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (q : V × ℝ) (t : ℝ) =>
        iteratedDeriv j (fun t => F (q.1, t)) t) (p, p.2) := by
      have hc : ContDiffAt ℝ ∞ (fun r : (V × ℝ) × ℝ => ((r.1.1, r.2) : V × ℝ)) (p, p.2) := by fun_prop
      have hF' : ContDiffAt ℝ ∞ F ((p, p.2).1.1, (p, p.2).2) := by simpa using hF
      exact (ih hF').comp (p, p.2) hc
    have hd := ContDiffAt.fderiv hu (contDiffAt_snd (p := p)) top_add_one_le
    have ha := hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    refine ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    show iteratedDeriv (j + 1) (fun t => F (q.1, t)) q.2
      = fderiv ℝ (fun t => iteratedDeriv j (fun t => F (q.1, t)) t) q.2 1
    rw [iteratedDeriv_succ]
    rfl

/-- **Mixed partials at `0` are `C^∞` in the parameter.** -/
theorem pd2_cd {Φ : V × ℝ × ℝ → ℝ} {w0 : V} (hΦ : ContDiffAt ℝ ∞ Φ (w0, 0, 0)) (i j : ℕ) :
    ContDiffAt ℝ ∞ (fun w => pd2 (fun s t => Φ (w, s, t)) i j 0 0) w0 := by
  have h1 : ContDiffAt ℝ ∞ (fun p : (V × ℝ) × ℝ => Φ (p.1.1, p.1.2, p.2)) ((w0, 0), 0) :=
    hΦ.comp ((w0, 0), 0) (by fun_prop)
  have h2 := par_deriv_pt h1 j
  have h3 : ContDiffAt ℝ ∞ (fun r : V × ℝ => iteratedDeriv j (fun t => Φ (r.1, r.2, t)) 0) (w0, 0) :=
    h2.comp (w0, 0) (f := fun r : V × ℝ => ((r, 0) : (V × ℝ) × ℝ)) (by fun_prop)
  have h4 := par_deriv_pt h3 i
  exact h4.comp w0 (f := fun w : V => ((w, 0) : V × ℝ)) (by fun_prop)

variable {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cd_pfd {Φ : E → ℝ → ℝ → ℝ} {g v : Q → E} {s r : Q → ℝ} {q0 : Q}
    (hΦ : ContDiffAt ℝ ∞ (fun p : E × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) (g q0, s q0, r q0)) (hg : ContDiffAt ℝ ∞ g q0)
    (hv : ContDiffAt ℝ ∞ v q0) (hs : ContDiffAt ℝ ∞ s q0) (hr : ContDiffAt ℝ ∞ r q0) :
    ContDiffAt ℝ ∞ (fun q => fderiv ℝ (fun c => Φ c (s q) (r q)) (g q) (v q)) q0 := by
  have hm : ContDiffAt ℝ ∞ (fun p : Q × E => ((p.2, s p.1, r p.1) : E × ℝ × ℝ)) (q0, g q0) :=
    contDiffAt_snd.prodMk ((hs.comp _ contDiffAt_fst).prodMk (hr.comp _ contDiffAt_fst))
  have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (q : Q) (c : E) => Φ c (s q) (r q)) (q0, g q0) := by
    show ContDiffAt ℝ ∞ ((fun p : E × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) ∘ fun p : Q × E => ((p.2, s p.1, r p.1) : E × ℝ × ℝ))
      (q0, g q0)
    exact hΦ.comp (q0, g q0) hm
  exact (ContDiffAt.fderiv hu hg top_add_one_le).clm_apply hv

theorem cd_pd1 {Φ : E → ℝ → ℝ → ℝ} {g : Q → E} {s r : Q → ℝ} {q0 : Q}
    (hΦ : ContDiffAt ℝ ∞ (fun p : E × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) (g q0, s q0, r q0)) (hg : ContDiffAt ℝ ∞ g q0)
    (hs : ContDiffAt ℝ ∞ s q0) (hr : ContDiffAt ℝ ∞ r q0) :
    ContDiffAt ℝ ∞ (fun q => deriv (fun s' => Φ (g q) s' (r q)) (s q)) q0 := by
  have hm : ContDiffAt ℝ ∞ (fun p : Q × ℝ => ((g p.1, p.2, r p.1) : E × ℝ × ℝ)) (q0, s q0) :=
    (hg.comp _ contDiffAt_fst).prodMk (contDiffAt_snd.prodMk (hr.comp _ contDiffAt_fst))
  have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (q : Q) (s' : ℝ) => Φ (g q) s' (r q)) (q0, s q0) := by
    show ContDiffAt ℝ ∞ ((fun p : E × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) ∘ fun p : Q × ℝ => ((g p.1, p.2, r p.1) : E × ℝ × ℝ))
      (q0, s q0)
    exact hΦ.comp (q0, s q0) hm
  exact (ContDiffAt.fderiv hu hs top_add_one_le).clm_apply contDiffAt_const

theorem cd_pd2 {Φ : E → ℝ → ℝ → ℝ} {g : Q → E} {s r : Q → ℝ} {q0 : Q}
    (hΦ : ContDiffAt ℝ ∞ (fun p : E × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) (g q0, s q0, r q0)) (hg : ContDiffAt ℝ ∞ g q0)
    (hs : ContDiffAt ℝ ∞ s q0) (hr : ContDiffAt ℝ ∞ r q0) :
    ContDiffAt ℝ ∞ (fun q => deriv (fun r' => Φ (g q) (s q) r') (r q)) q0 := by
  have hm : ContDiffAt ℝ ∞ (fun p : Q × ℝ => ((g p.1, s p.1, p.2) : E × ℝ × ℝ)) (q0, r q0) :=
    (hg.comp _ contDiffAt_fst).prodMk ((hs.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (q : Q) (r' : ℝ) => Φ (g q) (s q) r') (q0, r q0) := by
    show ContDiffAt ℝ ∞ ((fun p : E × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) ∘ fun p : Q × ℝ => ((g p.1, s p.1, p.2) : E × ℝ × ℝ))
      (q0, r q0)
    exact hΦ.comp (q0, r q0) hm
  exact (ContDiffAt.fderiv hu hr top_add_one_le).clm_apply contDiffAt_const

end gen

theorem pd2_eq_of_box {f g : ℝ → ℝ → ℝ} (h : ∀ s ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ∀ t ∈ Ioo (-(1 / 40) : ℝ) (1 / 40),
    f s t = g s t) (i j : ℕ) : pd2 f i j 0 0 = pd2 g i j 0 0 := by
  unfold pd2
  exact iteratedDeriv_eq_of_box (fun s hs => iteratedDeriv_eq_of_box (h s hs) j) i

/-! ### The three representatives -/

/-- `Φ₀((ψ, v), s, t) = ψ(F(v + s e₄ + t e₅) − F(v) − s∂₄F(v) − t∂₅F(v))` (`Q₀ = ΨR_rest(·, ·, 0)`). -/
def Phi0 (q : (ℝ × (Fin 9 → ℝ)) × ℝ × ℝ) : ℝ :=
  q.1.1 * (Fv (q.1.2 + q.2.1 • dirv 0 + q.2.2 • dirv 1) - Fv q.1.2 - q.2.1 * fderiv ℝ Fv q.1.2 (dirv 0)
    - q.2.2 * fderiv ℝ Fv q.1.2 (dirv 1))

/-- The `Cof` polynomial of `R₁` at the shifted jet. -/
def R1A (v : Fin 9 → ℝ) (s t : ℝ) : ℝ :=
  (Cof c100 (v 0) (v 1) (v 2) (v 3) (v 4 + s) (v 5 + t) + Cof c110 (v 0) (v 1) (v 2) (v 3) (v 4 + s) (v 5 + t) * v 7)
    + 2 * Cof c200 (v 0) (v 1) (v 2) (v 3) (v 4 + s) (v 5 + t) * v 6
    + 3 * Cof c300 (v 0) (v 1) (v 2) (v 3) (v 4 + s) (v 5 + t) * v 6 ^ 2

/-- `R₂` at the shifted jet. -/
def R2A (v : Fin 9 → ℝ) (s t : ℝ) : ℝ :=
  Cof c200 (v 0) (v 1) (v 2) (v 3) (v 4 + s) (v 5 + t) + 3 * Cof c300 (v 0) (v 1) (v 2) (v 3) (v 4 + s) (v 5 + t) * v 6

/-- The parameter of `Φ₁`: `(ψ, v, C, C′)`. -/
abbrev P1 := ℝ × (Fin 9 → ℝ) × CC × CC

/-- `Φ₁` (the representative `G1` with free profile). -/
def Phi1 (q : P1 × ℝ × ℝ) : ℝ :=
  q.1.1 * (R1A q.1.2.1 q.2.1 q.2.2 - R1A q.1.2.1 0 0)
    - (fderiv ℝ (fun C => PhiA C q.2.1 q.2.2) q.1.2.2.1 q.1.2.2.2
      + q.2.2 * deriv (fun s => PhiA q.1.2.2.1 s q.2.2) q.2.1)

/-- The parameter of `Φ₂`: `(ψ, v, c, c′, C)`. -/
abbrev P2 := ℝ × (Fin 9 → ℝ) × P4 × P4 × CC

/-- `Φ₂` (the representative `G2` with free profile). -/
def Phi2 (q : P2 × ℝ × ℝ) : ℝ :=
  q.1.1 * R2A q.1.2.1 q.2.1 q.2.2
    - (fderiv ℝ (fun c => PhiB c q.2.1 q.2.2) q.1.2.2.1 q.1.2.2.2.1 / 2
      + q.2.2 * (deriv (fun s => PhiB q.1.2.2.1 s q.2.2) q.2.1 / 2)
      + deriv (fun r => PhiA q.1.2.2.2.2 q.2.1 r) q.2.2)

theorem cd_RA {v : Fin 9 → ℝ} (h : alG (v 0) (v 4) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (Fin 9 → ℝ) × ℝ × ℝ => R1A q.1 q.2.1 q.2.2) (v, 0, 0) ∧
      ContDiffAt ℝ ∞ (fun q : (Fin 9 → ℝ) × ℝ × ℝ => R2A q.1 q.2.1 q.2.2) (v, 0, 0) := by
  have h0 : alG ((v, (0 : ℝ), (0 : ℝ)).1 0) ((v, (0 : ℝ), (0 : ℝ)).1 4 + (v, (0 : ℝ), (0 : ℝ)).2.1) ≠ 0 := by simpa using h
  have hJ := contDiffAt_Jinv_comp (k := fun q : (Fin 9 → ℝ) × ℝ × ℝ => q.1 0) (u0 := fun q => q.1 4 + q.2.1)
    (u1 := fun q => q.1 5 + q.2.2) (x := (v, 0, 0)) (by fun_prop) (by fun_prop) (by fun_prop) h0
  have hA := contDiffAt_alG_comp (k := fun q : (Fin 9 → ℝ) × ℝ × ℝ => q.1 0) (u0 := fun q => q.1 4 + q.2.1)
    (x := (v, 0, 0)) (by fun_prop) (by fun_prop)
  have h4 : 4 * alG ((v, (0 : ℝ), (0 : ℝ)).1 0) ((v, (0 : ℝ), (0 : ℝ)).1 4 + (v, (0 : ℝ), (0 : ℝ)).2.1) ≠ 0 :=
    mul_ne_zero (by norm_num) h0
  constructor
  · unfold R1A Cof c100 c110 c200 c300
    fun_prop (disch := first | exact h0 | exact h4)
  · unfold R2A Cof c200 c300
    fun_prop (disch := first | exact h0 | exact h4)

theorem cd_Phi0 {ψ : ℝ} {v : Fin 9 → ℝ} (h : alG (v 0) (v 4) ≠ 0) : ContDiffAt ℝ ∞ Phi0 ((ψ, v), 0, 0) := by
  have hs : ContDiffAt ℝ ∞ (fun q : (ℝ × (Fin 9 → ℝ)) × ℝ × ℝ => q.1.2 + q.2.1 • dirv 0 + q.2.2 • dirv 1)
      ((ψ, v), 0, 0) := by fun_prop
  have hv0 : alG ((((ψ, v), (0 : ℝ), (0 : ℝ)).1.2 + ((ψ, v), (0 : ℝ), (0 : ℝ)).2.1 • dirv 0
      + ((ψ, v), (0 : ℝ), (0 : ℝ)).2.2 • dirv 1) 0)
      ((((ψ, v), (0 : ℝ), (0 : ℝ)).1.2 + ((ψ, v), (0 : ℝ), (0 : ℝ)).2.1 • dirv 0
      + ((ψ, v), (0 : ℝ), (0 : ℝ)).2.2 • dirv 1) 4) ≠ 0 := by simpa using h
  have h1 := (cd_Fv hv0).comp ((ψ, v), 0, 0) hs
  have h2 := (cd_Fv h).comp ((ψ, v), 0, 0) (f := fun q : (ℝ × (Fin 9 → ℝ)) × ℝ × ℝ => q.1.2) (by fun_prop)
  have h3 : ∀ e, ContDiffAt ℝ ∞ (fun q : (ℝ × (Fin 9 → ℝ)) × ℝ × ℝ => fderiv ℝ Fv q.1.2 e) ((ψ, v), 0, 0) := fun e =>
    (((cd_Fv h).fderiv_right (m := ∞) (by simp)).comp ((ψ, v), 0, 0)
      (f := fun q : (ℝ × (Fin 9 → ℝ)) × ℝ × ℝ => q.1.2) (by fun_prop)).clm_apply contDiffAt_const
  unfold Phi0
  exact contDiffAt_fst.fst.mul (((h1.sub h2).sub (contDiffAt_snd.fst.mul (h3 _))).sub (contDiffAt_snd.snd.mul (h3 _)))

theorem cd_Phi1 {q : P1} (h : alG (q.2.1 0) (q.2.1 4) ≠ 0) (h1 : alG q.2.2.1.1.2.1 (q.2.2.1.1.2.2.1 + 0) ≠ 0)
    (h2 : alG q.2.2.1.1.2.1 q.2.2.1.1.2.2.1 ≠ 0) : ContDiffAt ℝ ∞ Phi1 (q, 0, 0) := by
  obtain ⟨hR, -⟩ := cd_RA h
  have hR1 := hR.comp (q, 0, 0) (f := fun p : P1 × ℝ × ℝ => ((p.1.2.1, p.2.1, p.2.2) : (Fin 9 → ℝ) × ℝ × ℝ))
    (by fun_prop)
  have hR0 := hR.comp (q, 0, 0) (f := fun p : P1 × ℝ × ℝ => ((p.1.2.1, 0, 0) : (Fin 9 → ℝ) × ℝ × ℝ)) (by fun_prop)
  have hA := cd_PhiA (C0 := q.2.2.1) (s0 := 0) (r0 := 0) h1 h2
  have tY := cd_pfd (Φ := PhiA) (g := fun p : P1 × ℝ × ℝ => p.1.2.2.1) (v := fun p => p.1.2.2.2)
    (s := fun p => p.2.1) (r := fun p => p.2.2) (q0 := (q, 0, 0)) hA (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have ts := cd_pd1 (Φ := PhiA) (g := fun p : P1 × ℝ × ℝ => p.1.2.2.1) (s := fun p => p.2.1) (r := fun p => p.2.2)
    (q0 := (q, 0, 0)) hA (by fun_prop) (by fun_prop) (by fun_prop)
  unfold Phi1
  exact (contDiffAt_fst.fst.mul (hR1.sub hR0)).sub (tY.add (contDiffAt_snd.snd.mul ts))

theorem cd_Phi2 {q : P2} (h : alG (q.2.1 0) (q.2.1 4) ≠ 0) (hB : alG q.2.2.1.2.1 (q.2.2.1.2.2.1 + 0) ≠ 0)
    (h1 : alG q.2.2.2.2.1.2.1 (q.2.2.2.2.1.2.2.1 + 0) ≠ 0) (h2 : alG q.2.2.2.2.1.2.1 q.2.2.2.2.1.2.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ Phi2 (q, 0, 0) := by
  obtain ⟨-, hR⟩ := cd_RA h
  have hR1 := hR.comp (q, 0, 0) (f := fun p : P2 × ℝ × ℝ => ((p.1.2.1, p.2.1, p.2.2) : (Fin 9 → ℝ) × ℝ × ℝ))
    (by fun_prop)
  have hPB := cd_PhiB (c := fun p : P4 × ℝ × ℝ => p.1) (s := fun p => p.2.1) (r := fun p => p.2.2)
    (x := (q.2.2.1, 0, 0)) (by fun_prop) (by fun_prop) (by fun_prop) hB
  have hA := cd_PhiA (C0 := q.2.2.2.2) (s0 := 0) (r0 := 0) h1 h2
  have t1 := cd_pfd (Φ := PhiB) (g := fun p : P2 × ℝ × ℝ => p.1.2.2.1) (v := fun p => p.1.2.2.2.1)
    (s := fun p => p.2.1) (r := fun p => p.2.2) (q0 := (q, 0, 0)) hPB (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have t2 := cd_pd1 (Φ := PhiB) (g := fun p : P2 × ℝ × ℝ => p.1.2.2.1) (s := fun p => p.2.1) (r := fun p => p.2.2)
    (q0 := (q, 0, 0)) hPB (by fun_prop) (by fun_prop) (by fun_prop)
  have t3 := cd_pd2 (Φ := PhiA) (g := fun p : P2 × ℝ × ℝ => p.1.2.2.2.2) (s := fun p => p.2.1) (r := fun p => p.2.2)
    (q0 := (q, 0, 0)) hA (by fun_prop) (by fun_prop) (by fun_prop)
  unfold Phi2
  exact (contDiffAt_fst.fst.mul hR1).sub (((t1.div_const 2).add (contDiffAt_snd.snd.mul (t2.div_const 2))).add t3)

/-! ### `Q_j = Φ_j(P(x), ·)` -/

variable (S : Shrinker) (D : SlowData)

/-- The jet vector of the background at `x`. -/
def vX (α x : ℝ) : Fin 9 → ℝ := vJ (S.k x) (S.m x) (S.p x) (S.q x) (aV D α x)

theorem shift_vX (α x s t : ℝ) :
    vJ (S.k x) (S.m x) (S.p x) (S.q x) (shift3 (aV D α x) s t 0) = vX S D α x + s • dirv 0 + t • dirv 1 := by
  funext l; fin_cases l <;> simp [vJ, vX, shift3, dirv, Pi.single_apply]

theorem Q0_rep (Ψ : ℝ → ℝ) (α x : ℝ) (hb : alG (S.k x) (aV D α x 0) ≠ 0) (s t : ℝ) :
    Q0 S D Ψ α x s t = Phi0 ((Ψ x, vX S D α x), s, t) := by
  rw [Q0_eq]
  unfold qc0 Rr dFX Phi0
  rw [dF_eq_fderiv 0 _ _ _ _ _ hb, dF_eq_fderiv 1 _ _ _ _ _ hb, FX_eq_Fv, FX_eq_Fv, shift_vX]
  simp only [vX]
  ring

theorem R1c_rep (α x s t : ℝ) : R1c S D α x s t = R1A (vX S D α x) s t - R1A (vX S D α x) 0 0 := by
  unfold R1c dFX R1A
  rw [dF2_eq]
  simp [vX, vJ, cS, cU]

theorem R2c_rep (α x s t : ℝ) : R2c S D α x s t = R2A (vX S D α x) s t := by
  unfold R2c R2A; simp [vX, vJ, cS]

/-- The profile of `Φ₁`. -/
def P1X (Ψ : ℝ → ℝ) (α x : ℝ) : P1 := (Ψ x, vX S D α x, CCof S D Ψ α x, CCd S D Ψ α x)
/-- The profile of `Φ₂`. -/
def P2X (Ψ : ℝ → ℝ) (α x : ℝ) : P2 := (Ψ x, vX S D α x, cY S D Ψ α x, cYd S D Ψ α x, CCof S D Ψ α x)

theorem G1_rep (Ψ : ℝ → ℝ) (α x : ℝ) (z : ℝ × ℝ) : G1 S D Ψ α x z = Phi1 (P1X S D Ψ α x, z.1, z.2) := by
  unfold G1 Phi1 P1X; rw [R1c_rep]

theorem G2_rep (Ψ : ℝ → ℝ) (α x : ℝ) (z : ℝ × ℝ) : G2 S D Ψ α x z = Phi2 (P2X S D Ψ α x, z.1, z.2) := by
  unfold G2 Phi2 P2X; rw [R2c_rep]

/-! ### Continuity of the `γ`'s on the strip -/

variable {Bf : Finset ℝ}

theorem cont_vX (α x : ℝ) : ContinuousAt (vX S D α) x := by
  obtain ⟨hk, hm, hp, hq⟩ := cont_prof S x
  exact cont_vJ hk hm hp hq fun j => cont_aV D α x j

theorem gam_cont {C : E02C} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf : F3Reg D Bf)
    (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) (j : Fin 3) {α : ℝ} (hα : |α| ≤ 5e-4) :
    ContinuousOn (gam00 S D (PsiI S D j) α) (Icc S.xChi0 S.xChi1) ∧
    ContinuousOn (gam01 S D (PsiI S D j) α) (Icc S.xChi0 S.xChi1) ∧
    ContinuousOn (gam11 S D (PsiI S D j) α) (Icc S.xChi0 S.xChi1) ∧
    ContinuousOn (gam02 S D (PsiI S D j) α) (Icc S.xChi0 S.xChi1) ∧
    ContinuousOn (gam12 S D (PsiI S D j) α) (Icc S.xChi0 S.xChi1) ∧
    ContinuousOn (gam22 S D (PsiI S D j) α) (Icc S.xChi0 S.xChi1) := by
  set Ψ := PsiI S D j
  have h00 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hsub : Icc S.xChi0 S.xChi1 ⊆ Icc 0 S.xChi1 := Icc_subset_Icc h00 le_rfl
  have h61 : Icc 0 S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by
    have : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
    linarith [hx.2]⟩
  have hΨ := contDiffOn_PsiI S D hf j
  have hal : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ z ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), alG (S.k x) (aV D α x 0 + z) ≠ 0 :=
    fun x hx z hz => al_state S D hT hag (hsub hx) hα (abs_lt.2 ⟨hz.1, hz.2⟩)
  have hb : ∀ x ∈ Icc S.xChi0 S.xChi1, alG (S.k x) (aV D α x 0) ≠ 0 := fun x hx => al0 (hal x hx 0 zero_mem_box)
  have hx61 : ∀ x ∈ Icc S.xChi0 S.xChi1, x ∈ Ioo (-1 : ℝ) 61 := fun x hx => h61 (hsub hx)
  have cP : ∀ x ∈ Icc S.xChi0 S.xChi1, ContinuousAt Ψ x := fun x hx => by
    simpa using cont_Psij hΨ (hx61 x hx) 0 (by norm_num)
  -- `Q₀`
  have e0 : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ i k : ℕ, pd2 (Q0 S D Ψ α x) i k 0 0
      = pd2 (fun s t => Phi0 ((Ψ x, vX S D α x), s, t)) i k 0 0 := fun x hx i k =>
    pd2_eq_of_box (fun s _ t _ => Q0_rep S D Ψ α x (hb x hx) s t) i k
  have c0 : ∀ i k : ℕ, ∀ x ∈ Icc S.xChi0 S.xChi1,
      ContinuousWithinAt (fun x => pd2 (Q0 S D Ψ α x) i k 0 0) (Icc S.xChi0 S.xChi1) x := by
    intro i k x hx
    have hc := ((pd2_cd (cd_Phi0 (ψ := Ψ x) (by simpa [vX, vJ, aV] using hb x hx)) i k).continuousAt.comp
      (f := fun y => (Ψ y, vX S D α y)) ((cP x hx).prodMk (cont_vX S D α x)))
      |>.continuousWithinAt (s := Icc S.xChi0 S.xChi1)
    exact hc.congr (fun y hy => e0 y hy i k) (e0 x hx i k)
  -- `Q₁`, `Q₂`
  have e1 : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ i k : ℕ, pd2 (Q1 S D Ψ α x) i k 0 0
      = pd2 (fun s t => Phi1 (P1X S D Ψ α x, s, t)) i k 0 0 := fun x hx i k =>
    pd2_eq_of_box (fun s hs t ht => by
      rw [Q1_eq S D (hal x hx s hs) (abDiff_of S D hΨ (hx61 x hx) (hal x hx) hs),
        qc1_eq_G1 S D hΨ (hx61 x hx) (hal x hx) (z := (s, t)) ⟨hs, ht⟩, G1_rep]) i k
  have e2 : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ i k : ℕ, pd2 (Q2 S D Ψ α x) i k 0 0
      = pd2 (fun s t => Phi2 (P2X S D Ψ α x, s, t)) i k 0 0 := fun x hx i k =>
    pd2_eq_of_box (fun s hs t ht => by
      rw [Q2_eq S D (hal x hx s hs) (abDiff_of S D hΨ (hx61 x hx) (hal x hx) hs),
        qc2_eq_G2 S D hΨ (hx61 x hx) (hal x hx) (z := (s, t)) ⟨hs, ht⟩, G2_rep]) i k
  have c1 : ∀ i k : ℕ, ∀ x ∈ Icc S.xChi0 S.xChi1,
      ContinuousWithinAt (fun x => pd2 (Q1 S D Ψ α x) i k 0 0) (Icc S.xChi0 S.xChi1) x := by
    intro i k x hx
    have hp : ContinuousAt (P1X S D Ψ α) x :=
      (cP x hx).prodMk ((cont_vX S D α x).prodMk ((cont_CCof S D hΨ (hx61 x hx)).prodMk
        (cont_CCd S D hΨ (hx61 x hx))))
    have hcd := cd_Phi1 (q := P1X S D Ψ α x) (by simpa [P1X, vX, vJ, aV] using hb x hx)
      (by simpa [P1X, CCof, cY] using hal x hx 0 zero_mem_box) (by simpa [P1X, CCof, cY] using hb x hx)
    have hc := ((pd2_cd hcd i k).continuousAt.comp (f := P1X S D Ψ α) hp)
      |>.continuousWithinAt (s := Icc S.xChi0 S.xChi1)
    exact hc.congr (fun y hy => e1 y hy i k) (e1 x hx i k)
  have c2 : ∀ i k : ℕ, ∀ x ∈ Icc S.xChi0 S.xChi1,
      ContinuousWithinAt (fun x => pd2 (Q2 S D Ψ α x) i k 0 0) (Icc S.xChi0 S.xChi1) x := by
    intro i k x hx
    have hp : ContinuousAt (P2X S D Ψ α) x :=
      (cP x hx).prodMk ((cont_vX S D α x).prodMk ((cont_cY S D hΨ (hx61 x hx)).prodMk
        ((cont_cYd S D hΨ (hx61 x hx)).prodMk (cont_CCof S D hΨ (hx61 x hx)))))
    have hcd := cd_Phi2 (q := P2X S D Ψ α x) (by simpa [P2X, vX, vJ, aV] using hb x hx)
      (by simpa [P2X, cY] using hal x hx 0 zero_mem_box) (by simpa [P2X, CCof, cY] using hal x hx 0 zero_mem_box)
      (by simpa [P2X, CCof, cY] using hb x hx)
    have hc := ((pd2_cd hcd i k).continuousAt.comp (f := P2X S D Ψ α) hp)
      |>.continuousWithinAt (s := Icc S.xChi0 S.xChi1)
    exact hc.congr (fun y hy => e2 y hy i k) (e2 x hx i k)
  have g22 : gam22 S D Ψ α = fun x => pd2 (Q2 S D Ψ α x) 0 0 0 0 := by funext x; simp [gam22, pd2]
  refine ⟨fun x hx => (c0 2 0 x hx).div_const 2, fun x hx => c0 1 1 x hx, fun x hx => (c0 0 2 x hx).div_const 2,
    fun x hx => c1 1 0 x hx, fun x hx => c1 0 1 x hx, ?_⟩
  rw [g22]; exact fun x hx => c2 0 0 x hx

/-- **`NlIntGam` holds.** -/
theorem nlIntGam_of {C : E02C} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf : F3Reg D Bf)
    (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) : NlIntGam S D := by
  refine ⟨fun j α hα => ?_⟩
  have h01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  obtain ⟨a, b, c, d, e, f⟩ := gam_cont S D hlo hhi hf hT hag j hα
  have ii : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc S.xChi0 S.xChi1) → IntervalIntegrable g volume S.xChi0 S.xChi1 :=
    fun hg => (by rw [uIcc_of_le h01]; exact hg : ContinuousOn _ (uIcc _ _)).intervalIntegrable
  exact ⟨ii a, ii b, ii c, ii d, ii e, ii f⟩

/-- **`NlPair` at `modC`/`e02C`, unconditional on the M6 obligations**: from the certified `NumNl₀`, the structural
`F3Reg`, the certified `NumE0T` and the tip box. -/
theorem nlPair_of_modC3 {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ}
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (h0 : NumNl0 S D modC) (hf : F3Reg D Bf)
    (hT : NumE0T S D e02C) : NlPair S D modC B :=
  nlPair_of_modC2 hlo hhi h0 hf hT (nlIntGam_of S D hlo hhi hf hT six_ag_lt)

/-- info: 'CWFlow.Hairclip.ModM.nlPair_of_modC3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of_modC3

/-! ### `ModHyp2` (RM3 F-3) -/

/-- `ModHyp` with `nl : NlPair` replaced by `NumNl₀ + F3Reg` (new file; `Statement.lean` unchanged). -/
structure ModHyp2 (C : ModC) (CE : EIC) (C2 : E02C) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) : Prop where
  arith : ModArith C CE C2
  num : NumMod S D C C2
  spec : NumSpectral S D C2
  e0t : NumE0T S D C2
  e0n : NumE0N S D C2
  nl0 : NumNl0 S D C
  /-- structural [hand]: `f₃` is the even extension of `χF − aη₁ − bη₃` (text sentence owed) -/
  f3r : F3Reg D Bf
  tipLo : -2.25 ≤ S.sigmaTip
  tipHi : S.sigmaTip ≤ -2.249
  reg : EIReg D B w
  tip : E02Tip w
  f3c : Continuous D.f3
  cons : Constraints S D w
  modEq : ModEq S D α a b β w
  valid : ValidityBox S α w
  e0box : E0Box α w
  jet16 : JetBox16 w
  agmin : 0 < C2.AG_MIN
  ebox : EBox S α w
  numT : NumEIT S D B CE
  d1core : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0, |deriv w x| ≤ 0.02

/-- `ModHyp2 → ModHyp` at `modC`/`e02C`. -/
theorem ModHyp2.toModHyp {S : Shrinker} {D : SlowData} {CE : EIC} {B Bf : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ}
    (h : ModHyp2 S D modC CE e02C B Bf α a b β w) : ModHyp S D modC CE e02C B α a b β w :=
  { arith := h.arith, num := h.num, spec := h.spec, e0t := h.e0t, e0n := h.e0n,
    nl := nlPair_of_modC3 h.tipLo h.tipHi h.nl0 h.f3r h.e0t,
    tipLo := h.tipLo, tipHi := h.tipHi, reg := h.reg, tip := h.tip, f3c := h.f3c, cons := h.cons,
    modEq := h.modEq, valid := h.valid, e0box := h.e0box, jet16 := h.jet16, agmin := h.agmin, ebox := h.ebox,
    numT := h.numT, d1core := h.d1core }

/-- info: 'CWFlow.Hairclip.ModM.ModHyp2.toModHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ModHyp2.toModHyp

end CWFlow.Hairclip.ModM
