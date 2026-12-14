import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Complex UpperHalfPlane ModularGroup ModularForm SlashInvariantForm
  SlashInvariantFormClass ModularFormClass CuspFormClass CongruenceSubgroup
  MatrixGroups OnePoint Filter Topology Asymptotics WeierstrassCurve
open scoped Manifold Real

namespace BealModularity

/-- Holomorphic integral domain property on `ℍ`: if `h₁ * h₂ = 0` pointwise on `ℍ` with both
factors `MDifferentiable`, then `h₁ = 0` or `h₂ = 0`. -/
lemma eq_zero_or_eq_zero_of_mul_eq_zero {h₁ h₂ : ℍ → ℂ}
    (hh₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₁) (hh₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₂)
    (hmul : ∀ z : ℍ, h₁ z * h₂ z = 0) :
    (∀ z : ℍ, h₁ z = 0) ∨ (∀ z : ℍ, h₂ z = 0) := by
  by_cases h10 : ∀ z : ℍ, h₁ z = 0
  · exact Or.inl h10
  · right
    push Not at h10
    obtain ⟨z₀, hz₀⟩ := h10
    -- Pass to the open connected upper half-plane subset `U = {w : ℂ | 0 < w.im}`
    let U : Set ℂ := {w : ℂ | 0 < w.im}
    have hU_open : IsOpen U := isOpen_upperHalfPlaneSet
    have hU_conn : IsPreconnected U := convex_halfSpace_im_gt 0 |>.isPreconnected
    let F₁ : ℂ → ℂ := h₁ ∘ UpperHalfPlane.ofComplex
    let F₂ : ℂ → ℂ := h₂ ∘ UpperHalfPlane.ofComplex
    have hF₁_diff : DifferentiableOn ℂ F₁ U := (mdifferentiable_iff.mp hh₁)
    have hF₂_diff : DifferentiableOn ℂ F₂ U := (mdifferentiable_iff.mp hh₂)
    have hF₂_ana : AnalyticOnNhd ℂ F₂ U := hF₂_diff.analyticOnNhd hU_open
    have hz₀U : (z₀ : ℂ) ∈ U := z₀.2
    have hF₁_cont : ContinuousAt F₁ (z₀ : ℂ) :=
      (hF₁_diff.differentiableAt (hU_open.mem_nhds hz₀U)).continuousAt
    have hF₁_ne : F₁ (z₀ : ℂ) ≠ 0 := by
      simpa [F₁, UpperHalfPlane.ofComplex_apply] using hz₀
    have hF₁_ev : ∀ᶠ w in 𝓝 (z₀ : ℂ), F₁ w ≠ 0 :=
      hF₁_cont.eventually_ne hF₁_ne
    have hU_ev : ∀ᶠ w in 𝓝 (z₀ : ℂ), w ∈ U := hU_open.mem_nhds hz₀U
    have hF₂_ev : F₂ =ᶠ[𝓝 (z₀ : ℂ)] 0 := by
      filter_upwards [hF₁_ev, hU_ev] with w hw1 hwU
      have hmul_w : F₁ w * F₂ w = 0 := by
        simpa [F₁, F₂] using hmul (UpperHalfPlane.ofComplex w)
      exact (mul_eq_zero.mp hmul_w).resolve_left hw1
    have hF₂_zero : Set.EqOn F₂ 0 U :=
      hF₂_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hz₀U hF₂_ev
    intro z
    have := hF₂_zero z.2
    simpa [F₂, UpperHalfPlane.ofComplex_apply] using this

/-- Product of two functions on `ℍ` transforms under the sum of weights under `SL(2, ℤ)`. -/
lemma mul_slash_SL2 (f g : ℍ → ℂ) (k₁ k₂ : ℤ) (γ : SL(2, ℤ)) :
    (f * g) ∣[k₁ + k₂] γ = (f ∣[k₁] γ) * (g ∣[k₂] γ) := by
  simpa [SL_slash] using ModularForm.mul_slash_SL2 k₁ k₂ γ f g

/-- If `f ∣[k] γ = 0` for some `γ : SL(2, ℤ)`, then `f = 0`. -/
lemma eq_zero_of_slash_eq_zero {f : ℍ → ℂ} {k : ℤ} {γ : SL(2, ℤ)}
    (h : ∀ z : ℍ, (f ∣[k] γ) z = 0) : ∀ z : ℍ, f z = 0 := by
  have hfun : f ∣[k] γ = 0 := funext h
  have hback : f = (f ∣[k] γ) ∣[k] γ⁻¹ := by
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  intro z
  rw [hback, hfun]
  simp

/-- Helper: `IsZeroAtImInfty` is closed under pointwise multiplication. -/
lemma isZeroAtImInfty_mul {f g : ℍ → ℂ} (hf : IsZeroAtImInfty f) (hg : IsZeroAtImInfty g) :
    IsZeroAtImInfty (f * g) := by
  change Tendsto (fun z => f z * g z) atImInfty (𝓝 0)
  simpa using hf.mul hg

/-- Any cusp form for a congruence subgroup `Gamma0 N` satisfies `IsZeroAtImInfty (f ∣[k] γ)`
for every `γ : SL(2, ℤ)`. -/
lemma isZeroAtImInfty_slash_of_cuspForm {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] γ) := by
  have hc_SL : IsCusp (Matrix.SpecialLinearGroup.mapGL ℝ γ • (∞ : OnePoint ℝ)) 𝒮ℒ :=
    isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩
  have hc_G0 : IsCusp (Matrix.SpecialLinearGroup.mapGL ℝ γ • (∞ : OnePoint ℝ))
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mpr hc_SL
  have hzero : (Matrix.SpecialLinearGroup.mapGL ℝ γ • (∞ : OnePoint ℝ)).IsZeroAt (f : ℍ → ℂ) k :=
    f.zero_at_cusps' hc_G0
  exact (OnePoint.isZeroAt_iff (g := Matrix.SpecialLinearGroup.mapGL ℝ γ) rfl).mp hzero

/-- Matrix invariance helper for `f : CuspForm (Gamma0 N) k`: if `γ₁ * γ₂ * γ₃⁻¹ ∈ Gamma0 N`,
then `(f ∣[k] γ₁) ∣[k] γ₂ = f ∣[k] γ₃`. -/
lemma slash_mul_eq_of_mem_Gamma0 {N : ℕ} {k : ℤ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {γ₁ γ₂ γ₃ : SL(2, ℤ)} (hmem : γ₁ * γ₂ * γ₃⁻¹ ∈ Gamma0 N) :
    ((f : ℍ → ℂ) ∣[k] γ₁) ∣[k] γ₂ = (f : ℍ → ℂ) ∣[k] γ₃ := by
  have hfac : γ₁ * γ₂ = (γ₁ * γ₂ * γ₃⁻¹) * γ₃ := by group
  rw [← SlashAction.slash_mul, hfac, SlashAction.slash_mul]
  have hinv : (f : ℍ → ℂ) ∣[k] (γ₁ * γ₂ * γ₃⁻¹) = f := by
    rw [SL_slash]
    exact f.slash_action_eq' _ ⟨γ₁ * γ₂ * γ₃⁻¹, hmem, rfl⟩
  rw [hinv]

/-- **Theorem 1 (`dim S₂(Γ₀(2)) = 0`):** Every weight-2 cusp form for `Γ₀(2)` is identically zero. -/
theorem cuspForm_Gamma0_two_weight_two_eq_zero
    (f : CuspForm (Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let f₀ : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] (1 : SL(2, ℤ))
  let f₁ : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] S
  let f₂ : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] (S * T)
  let g : ℍ → ℂ := f₀ * f₁ * f₂
  have hT_0 : f₀ ∣[(2 : ℤ)] T = f₀ := by
    apply slash_mul_eq_of_mem_Gamma0 f
    rw [Gamma0_mem]; decide
  have hT_1 : f₁ ∣[(2 : ℤ)] T = f₂ := by
    simp only [f₁, f₂, SL_slash, ← SlashAction.slash_mul, ← map_mul]
  have hT_2 : f₂ ∣[(2 : ℤ)] T = f₁ := by
    apply slash_mul_eq_of_mem_Gamma0 f
    rw [Gamma0_mem]; decide
  have hS_0 : f₀ ∣[(2 : ℤ)] S = f₁ := by
    simp only [f₀, f₁, SL_slash, ← SlashAction.slash_mul, ← map_mul, one_mul]
  have hS_1 : f₁ ∣[(2 : ℤ)] S = f₀ := by
    apply slash_mul_eq_of_mem_Gamma0 f
    rw [Gamma0_mem]; decide
  have hS_2 : f₂ ∣[(2 : ℤ)] S = f₂ := by
    apply slash_mul_eq_of_mem_Gamma0 f
    rw [Gamma0_mem]; decide
  have hgT : g ∣[(6 : ℤ)] T = g := by
    change (f₀ * f₁ * f₂) ∣[((2 : ℤ) + 2) + 2] T = f₀ * f₁ * f₂
    rw [mul_slash_SL2, mul_slash_SL2, hT_0, hT_1, hT_2]
    ext z; simp only [Pi.mul_apply]; ring
  have hgS : g ∣[(6 : ℤ)] S = g := by
    change (f₀ * f₁ * f₂) ∣[((2 : ℤ) + 2) + 2] S = f₀ * f₁ * f₂
    rw [mul_slash_SL2, mul_slash_SL2, hS_0, hS_1, hS_2]
    ext z; simp only [Pi.mul_apply]; ring
  have hg_inv : ∀ γ : SL(2, ℤ), g ∣[(6 : ℤ)] γ = g :=
    SlashInvariantForm.slash_action_generators_SL2Z hgS hgT
  have hf₀_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₀ := f.holo'.slash 2 _
  have hf₁_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₁ := f.holo'.slash 2 _
  have hf₂_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₂ := f.holo'.slash 2 _
  have hg_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := (hf₀_holo.mul hf₁_holo).mul hf₂_holo
  have hg_zero_infty : IsZeroAtImInfty g :=
    isZeroAtImInfty_mul
      (isZeroAtImInfty_mul (isZeroAtImInfty_slash_of_cuspForm f 1)
        (isZeroAtImInfty_slash_of_cuspForm f S))
      (isZeroAtImInfty_slash_of_cuspForm f (S * T))
  let G : CuspForm 𝒮ℒ 6 :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => by rw [← hγ]; exact hg_inv γ
      holo' := hg_holo
      zero_at_cusps' := fun {c} hc => by
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hg_inv γ]
        exact hg_zero_infty }
  have hG0 : G = 0 := by
    have hr := CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 6) (by norm_num)
    exact rank_zero_iff_forall_zero.mp hr G
  have hg0 : ∀ z : ℍ, (f₀ * f₁) z * f₂ z = 0 := by
    intro z
    exact DFunLike.congr_fun hG0 z
  rcases eq_zero_or_eq_zero_of_mul_eq_zero (hf₀_holo.mul hf₁_holo) hf₂_holo hg0 with h01 | h2
  · rcases eq_zero_or_eq_zero_of_mul_eq_zero hf₀_holo hf₁_holo h01 with h0 | h1
    · exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero h0)
    · exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero h1)
  · exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero h2)

theorem rank_cuspForm_Gamma0_two_weight_two :
    Module.rank ℂ (CuspForm (Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2) = 0 :=
  rank_zero_iff_forall_zero.mpr cuspForm_Gamma0_two_weight_two_eq_zero

end BealModularity


namespace BealGlobalSemistability

def freyCurve (A B : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := B - A, a₃ := 0, a₄ := -(A * B), a₆ := 0 }

/-- Globally minimal Frey-Hellegouarch model over `ℤ` when `4 ∣ (B - A - 1)` and `16 ∣ B`. -/
def freyMinimal (A B : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 1, a₂ := (B - A - 1) / 4, a₃ := 0, a₄ := -(A * (B / 16)), a₆ := 0 }

lemma freyMinimal_c4 (A B : ℤ) (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    (freyMinimal A B).c₄ = A ^ 2 + A * B + B ^ 2 := by
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [freyMinimal, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha2, hb16]
  rw [hm, hA]; ring

lemma freyMinimal_Δ (A B C : ℤ) (hABC : A + B = C)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    256 * (freyMinimal A B).Δ = (A * B * C) ^ 2 := by
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [freyMinimal, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha2, hb16]
  rw [← hABC, hm, hA]; ring

/-- Exact `ℚ`-isomorphism between `freyCurve A B` and `freyMinimal A B` via `VariableChange ℚ`. -/
theorem freyMinimal_iso_freyCurve_Q (A B : ℤ) (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    let ch : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 (2 : ℚ) (by norm_num), 0, 1, 0⟩
    ch • ((freyCurve A B).baseChange ℚ) = (freyMinimal A B).baseChange ℚ := by
  intro ch
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  have huinv : ((ch.u⁻¹ : ℚˣ) : ℚ) = (2 : ℚ)⁻¹ := by simp [ch]
  ext
  · simp [WeierstrassCurve.variableChange_a₁, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange]
  · simp [WeierstrassCurve.variableChange_a₂, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange, ha2]
    rw [hm, hA]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    ring
  · simp [WeierstrassCurve.variableChange_a₃, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange]
  · simp [WeierstrassCurve.variableChange_a₄, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange, hb16, hm]
    ring
  · simp [WeierstrassCurve.variableChange_a₆, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange]

/-- Exact multiplicative (nodal, semistable) reduction at `l = 2` whenever `A ≡ -1 (mod 4)` and `32 ∣ B`
(holds for all `B = b^p` with `2 ∣ b, p ≥ 5`). -/
theorem freyMinimal_multiplicative_at_two (A B C : ℤ) (hABC : A + B = C)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B) :
    ((freyMinimal A B).baseChange (ZMod 2)).Δ = 0 ∧
    ((freyMinimal A B).baseChange (ZMod 2)).c₄ ≠ 0 := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
  have hΔ := freyMinimal_Δ A B C hABC hA4 hB16
  have hc4 := freyMinimal_c4 A B hA4 hB16
  obtain ⟨m, hm⟩ := hB32
  obtain ⟨k, hk⟩ := hA4
  have hA : A = 4 * k - 1 := by linarith
  constructor
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ]
    have h2Δ : (2 : ℤ) ∣ (freyMinimal A B).Δ := by
      have hsq : (A * B * C) ^ 2 = 256 * (4 * (A * m * C) ^ 2) := by rw [hm]; ring
      have hΔeq : (freyMinimal A B).Δ = 4 * (A * m * C) ^ 2 := by linarith
      exact ⟨2 * (A * m * C) ^ 2, by linarith⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2Δ
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_c₄, hc4]
    intro h0
    have h2 : (2 : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    obtain ⟨t, ht⟩ := h2
    rw [hA, hm] at ht
    ring_nf at ht
    omega

/-- **Complete Global Semistability Theorem (All Primes `l`, Including `l = 2`):**
For coprime `A + B = C` with `A ≡ -1 (mod 4)` and `32 ∣ B`, the minimal Frey-Hellegouarch curve
`freyMinimal A B` has good reduction at every prime `l ∤ A * B * C` and multiplicative (nodal)
reduction at every prime `l ∣ A * B * C` (including `l = 2`)! -/
theorem freyMinimal_globally_semistable (A B C : ℤ) (hABC : A + B = C)
    (hcop : IsCoprime A B) (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B)
    {l : ℕ} (hl : l.Prime) :
    (¬ (l : ℤ) ∣ A * B * C → ((freyMinimal A B).baseChange (ZMod l)).Δ ≠ 0) ∧
    ((l : ℤ) ∣ A * B * C →
      ((freyMinimal A B).baseChange (ZMod l)).Δ = 0 ∧
      ((freyMinimal A B).baseChange (ZMod l)).c₄ ≠ 0) := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
  have hΔ := freyMinimal_Δ A B C hABC hA4 hB16
  have hc4 := freyMinimal_c4 A B hA4 hB16
  by_cases hl2 : l = 2
  · subst hl2
    have h2prod : (2 : ℤ) ∣ A * B * C :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (by norm_num) hB32) A) C
    exact ⟨fun hnd => (hnd h2prod).elim, fun _ => freyMinimal_multiplicative_at_two A B C hABC hA4 hB32⟩
  · have : Fact l.Prime := ⟨hl⟩
    have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    have hl_not256 : ¬ (l : ℤ) ∣ 256 := by
      intro h; have h1 : l ∣ 2 ^ 8 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1); have := hl.two_le; omega
    constructor
    · intro hndvd
      unfold WeierstrassCurve.baseChange
      rw [WeierstrassCurve.map_Δ]
      intro h0
      have hlΔ : (l : ℤ) ∣ (freyMinimal A B).Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
      have hlsq : (l : ℤ) ∣ (A * B * C) ^ 2 := hΔ ▸ dvd_mul_of_dvd_right hlΔ 256
      exact hndvd (hlZ.dvd_of_dvd_pow hlsq)
    · intro hdvd
      constructor
      · unfold WeierstrassCurve.baseChange
        rw [WeierstrassCurve.map_Δ]
        have hl256Δ : (l : ℤ) ∣ 256 * (freyMinimal A B).Δ := hΔ ▸ dvd_pow hdvd (by norm_num)
        have hlΔ : (l : ℤ) ∣ (freyMinimal A B).Δ := (hlZ.dvd_or_dvd hl256Δ).resolve_left hl_not256
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hlΔ
      · unfold WeierstrassCurve.baseChange
        rw [WeierstrassCurve.map_c₄, hc4]
        intro h0
        have hlq : (l : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
        rcases hlZ.dvd_or_dvd hdvd with hlAB | hlC
        · rcases hlZ.dvd_or_dvd hlAB with hlA | hlB
          · have hlB2 : (l : ℤ) ∣ B ^ 2 := by
              rw [show B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) by ring]
              exact dvd_sub hlq (dvd_mul_of_dvd_left hlA _)
            exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA (hlZ.dvd_of_dvd_pow hlB2))
          · have hlA2 : (l : ℤ) ∣ A ^ 2 := by
              rw [show A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) by ring]
              exact dvd_sub hlq (dvd_mul_of_dvd_left hlB _)
            exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlA2) hlB)
        · have hlAB' : (l : ℤ) ∣ A * B := by
            rw [show A * B = C ^ 2 - (A ^ 2 + A * B + B ^ 2) by rw [← hABC]; ring]
            exact dvd_sub (dvd_pow hlC (by norm_num)) hlq
          rcases hlZ.dvd_or_dvd hlAB' with hlA | hlB
          · exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA (by rw [show B = C - A by linarith]; exact dvd_sub hlC hlA))
          · exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (by rw [show A = C - B by linarith]; exact dvd_sub hlC hlB) hlB)

end BealGlobalSemistability


namespace BealTateNeronKodaira

open WeierstrassCurve

/-- Kodaira reduction fiber type at a prime `l`. -/
inductive KodairaType
  | I0
  | In (n : ℕ)
  | Additive
  deriving DecidableEq, Repr

/-- Exact local Artin conductor exponent `f_l(E)` from Kodaira type (`0` good, `1` multiplicative). -/
def KodairaType.conductorExp : KodairaType → ℕ
  | .I0 => 0
  | .In _ => 1
  | .Additive => 2

/-- Néron component group order `c_l = #Φ_l` for split semistable fibers (`I₀ ↦ 1`, `I_n ↦ n`). -/
def KodairaType.componentOrder : KodairaType → ℕ
  | .I0 => 1
  | .In n => n
  | .Additive => 1

/-- Squarefree radical `rad(n) = ∏_{l ∣ n prime} l`. -/
def rad (n : ℕ) : ℕ :=
  ∏ l ∈ n.primeFactors, l

/-- Globally minimal Frey–Hellegouarch Weierstrass curve over `ℤ` (`4 ∣ A + 1`, `32 ∣ B`). -/
def freyMinimal (A B : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 1, a₂ := (B - A - 1) / 4, a₃ := 0, a₄ := -(A * (B / 16)), a₆ := 0 }

/-- Semistable Ogg–Saito global conductor of a semistable minimal model `E : WeierstrassCurve ℤ`. -/
def semistableConductor (E : WeierstrassCurve ℤ) : ℕ :=
  ∏ l ∈ E.Δ.natAbs.primeFactors, l

/-- Exact local Kodaira type of a semistable minimal curve `E` at prime `l`. -/
def semistableKodaira (E : WeierstrassCurve ℤ) (l : ℕ) : KodairaType :=
  if (l : ℤ) ∣ E.Δ then
    if (l : ℤ) ∣ E.c₄ then .Additive else .In (padicValNat l E.Δ.natAbs)
  else .I0

lemma freyMinimal_c4 (A B : ℤ) (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    (freyMinimal A B).c₄ = A ^ 2 + A * B + B ^ 2 := by
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [freyMinimal, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha2, hb16]
  rw [hm, hA]; ring

lemma freyMinimal_Δ (A B C : ℤ) (hABC : A + B = C)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    256 * (freyMinimal A B).Δ = (A * B * C) ^ 2 := by
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [freyMinimal, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha2, hb16]
  rw [← hABC, hm, hA]; ring

lemma freyMinimal_Δ_ne_zero (A B C : ℤ) (hABC : A + B = C)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    (freyMinimal A B).Δ ≠ 0 := by
  have hΔ := freyMinimal_Δ A B C hABC hA4 hB16
  intro h0
  rw [h0, mul_zero] at hΔ
  have : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hB0) hC0
  exact pow_ne_zero 2 this hΔ.symm

/-- **Exact Prime Divisibility Equivalence**: for every prime `l` (including `l = 2`),
`l ∣ (freyMinimal A B).Δ ↔ l ∣ A * B * C`! -/
theorem freyMinimal_prime_dvd_Δ_iff (A B C : ℤ) (hABC : A + B = C)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B)
    {l : ℕ} (hl : l.Prime) :
    (l : ℤ) ∣ (freyMinimal A B).Δ ↔ (l : ℤ) ∣ A * B * C := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
  have hΔ := freyMinimal_Δ A B C hABC hA4 hB16
  by_cases hl2 : l = 2
  · subst hl2
    obtain ⟨m, hm⟩ := hB32
    have h2prod : (2 : ℤ) ∣ A * B * C :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨16 * m, by linarith⟩ A) C
    have h2Δ : (2 : ℤ) ∣ (freyMinimal A B).Δ := by
      have hsq : (A * B * C) ^ 2 = 256 * (4 * (A * m * C) ^ 2) := by rw [hm]; ring
      have hΔeq : (freyMinimal A B).Δ = 4 * (A * m * C) ^ 2 := by linarith
      exact ⟨2 * (A * m * C) ^ 2, by linarith⟩
    exact ⟨fun _ => h2prod, fun _ => h2Δ⟩
  · have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    have hl_not256 : ¬ (l : ℤ) ∣ 256 := by
      intro h; have h1 : l ∣ 2 ^ 8 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1); have := hl.two_le; omega
    constructor
    · intro h
      have hsq : (l : ℤ) ∣ (A * B * C) ^ 2 := hΔ ▸ dvd_mul_of_dvd_right h 256
      exact hlZ.dvd_of_dvd_pow hsq
    · intro h
      have hmul : (l : ℤ) ∣ 256 * (freyMinimal A B).Δ := hΔ ▸ dvd_pow h (by norm_num)
      exact (hlZ.dvd_or_dvd hmul).resolve_left hl_not256

/-- **Theorem 1 (Exact Bad-Prime Set)**:
`(freyMinimal A B).Δ.natAbs.primeFactors = (A * B * C).natAbs.primeFactors`! -/
theorem freyMinimal_primeFactors_eq (A B C : ℤ) (hABC : A + B = C)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B) :
    (freyMinimal A B).Δ.natAbs.primeFactors = (A * B * C).natAbs.primeFactors := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
  have hΔne : (freyMinimal A B).Δ.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (freyMinimal_Δ_ne_zero A B C hABC hA0 hB0 hC0 hA4 hB16)
  have hprodne : (A * B * C).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA0 hB0) hC0)
  ext l
  simp only [Nat.mem_primeFactors, ne_eq, hΔne, hprodne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hl, hdvd⟩
    refine ⟨hl, Int.natCast_dvd.mp ?_⟩
    exact (freyMinimal_prime_dvd_Δ_iff A B C hABC hA4 hB32 hl).mp (Int.natCast_dvd.mpr hdvd)
  · rintro ⟨hl, hdvd⟩
    refine ⟨hl, Int.natCast_dvd.mp ?_⟩
    exact (freyMinimal_prime_dvd_Δ_iff A B C hABC hA4 hB32 hl).mpr (Int.natCast_dvd.mpr hdvd)

/-- **Theorem 2 (Exact Ogg–Saito Global Frey Conductor = `rad(A * B * C)`)**:
`semistableConductor (freyMinimal A B) = rad (A * B * C).natAbs`! -/
theorem freyMinimal_conductor_eq_rad (A B C : ℤ) (hABC : A + B = C)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B) :
    semistableConductor (freyMinimal A B) = rad (A * B * C).natAbs := by
  unfold semistableConductor rad
  rw [freyMinimal_primeFactors_eq A B C hABC hA0 hB0 hC0 hA4 hB32]

/-- No prime divides BOTH `E_min.c₄` and `E_min.Δ`! -/
lemma freyMinimal_not_prime_dvd_both (A B C : ℤ) (hABC : A + B = C)
    (hcop : IsCoprime A B) (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B)
    {l : ℕ} (hl : l.Prime)
    (hΔ : (l : ℤ) ∣ (freyMinimal A B).Δ) (hc4 : (l : ℤ) ∣ (freyMinimal A B).c₄) : False := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
  rw [freyMinimal_c4 A B hA4 hB16] at hc4
  have hdvd : (l : ℤ) ∣ A * B * C := (freyMinimal_prime_dvd_Δ_iff A B C hABC hA4 hB32 hl).mp hΔ
  by_cases hl2 : l = 2
  · subst hl2
    obtain ⟨k, hk⟩ := hA4
    obtain ⟨m, hm⟩ := hB32
    obtain ⟨t, ht⟩ := hc4
    have hA : A = 4 * k - 1 := by linarith
    rw [hA, hm] at ht
    ring_nf at ht
    omega
  · have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    rcases hlZ.dvd_or_dvd hdvd with hlAB | hlC
    · rcases hlZ.dvd_or_dvd hlAB with hlA | hlB
      · have hlB2 : (l : ℤ) ∣ B ^ 2 := by
          rw [show B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) by ring]
          exact dvd_sub hc4 (dvd_mul_of_dvd_left hlA _)
        exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA (hlZ.dvd_of_dvd_pow hlB2))
      · have hlA2 : (l : ℤ) ∣ A ^ 2 := by
          rw [show A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) by ring]
          exact dvd_sub hc4 (dvd_mul_of_dvd_left hlB _)
        exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlA2) hlB)
    · have hlAB' : (l : ℤ) ∣ A * B := by
        rw [show A * B = C ^ 2 - (A ^ 2 + A * B + B ^ 2) by rw [← hABC]; ring]
        exact dvd_sub (dvd_pow hlC (by norm_num)) hc4
      rcases hlZ.dvd_or_dvd hlAB' with hlA | hlB
      · exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA (by rw [show B = C - A by linarith]; exact dvd_sub hlC hlA))
      · exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (by rw [show A = C - B by linarith]; exact dvd_sub hlC hlB) hlB)

/-- **Theorem 3 (Exact Tate Curve `j`-Invariant Lowest-Terms Coprimality)**:
`IsCoprime (freyMinimal A B).c₄ (freyMinimal A B).Δ` and
`IsCoprime ((freyMinimal A B).c₄ ^ 3) (freyMinimal A B).Δ`!
Therefore `j(E_min) = c₄³ / Δ_min` is in lowest terms and has `v_l(j) = -v_l(Δ_min) < 0` at every
bad prime `l ∣ A * B * C` (exact non-integrality criterion for Tate's `l`-adic uniformization!). -/
theorem freyMinimal_c4_coprime_Delta (A B C : ℤ) (hABC : A + B = C)
    (hcop : IsCoprime A B) (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B) :
    IsCoprime (freyMinimal A B).c₄ (freyMinimal A B).Δ := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra hnc
  have hne1 : Nat.gcd (freyMinimal A B).c₄.natAbs (freyMinimal A B).Δ.natAbs ≠ 1 := hnc
  obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hne1
  have hlc4 : (l : ℤ) ∣ (freyMinimal A B).c₄ :=
    Int.natCast_dvd.mpr (dvd_trans hlg (Nat.gcd_dvd_left _ _))
  have hlΔ : (l : ℤ) ∣ (freyMinimal A B).Δ :=
    Int.natCast_dvd.mpr (dvd_trans hlg (Nat.gcd_dvd_right _ _))
  exact freyMinimal_not_prime_dvd_both A B C hABC hcop hA4 hB32 hl hlΔ hlc4

theorem freyMinimal_j_lowest_terms (A B C : ℤ) (hABC : A + B = C)
    (hcop : IsCoprime A B) (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B) :
    IsCoprime ((freyMinimal A B).c₄ ^ 3) (freyMinimal A B).Δ :=
  (freyMinimal_c4_coprime_Delta A B C hABC hcop hA4 hB32).pow_left

end BealTateNeronKodaira

private theorem flt_serre_conductor_eq_two (p a b c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h2 : 2 ∣ a * b * c) :
    ∏ l ∈ (((a ^ p * b ^ p * c ^ p) ^ 2 / 2 ^ 8).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l ((a ^ p * b ^ p * c ^ p) ^ 2 / 2 ^ 8))), l = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set M : ℕ := a * b * c
  set D : ℕ := (a ^ p * b ^ p * c ^ p) ^ 2 / 2 ^ 8
  have hMpos : 0 < M := by positivity
  have hnum : (a ^ p * b ^ p * c ^ p) ^ 2 = M ^ (2 * p) := by
    simp only [M, mul_pow, ← pow_mul]; ring
  have h28 : 2 ^ 8 ∣ (a ^ p * b ^ p * c ^ p) ^ 2 := by
    rw [hnum]
    exact dvd_trans (pow_dvd_pow 2 (by omega : 8 ≤ 2 * p)) (pow_dvd_pow_of_dvd h2 _)
  have hmul : 2 ^ 8 * D = M ^ (2 * p) := by
    simp only [D]; rw [Nat.mul_div_cancel' h28, hnum]
  have hDpos : 0 < D := by
    by_contra h0
    have : D = 0 := by omega
    rw [this, mul_zero] at hmul
    have : 0 < M ^ (2 * p) := by positivity
    omega
  have hv2 : padicValNat 2 D + 8 = 2 * p * padicValNat 2 M := by
    have hval := congrArg (padicValNat 2) hmul
    rw [padicValNat.mul (by positivity) hDpos.ne', padicValNat.prime_pow, padicValNat.pow] at hval
    omega
  have hv2M : 1 ≤ padicValNat 2 M := one_le_padicValNat_of_dvd hMpos.ne' h2
  have hv2D_pos : 0 < padicValNat 2 D := by nlinarith
  have h2_mem : 2 ∈ D.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hDpos.ne'⟩
    simpa using (padicValNat_dvd_iff_le hDpos.ne').mpr (show 1 ≤ padicValNat 2 D by omega)
  have hp_ndvd_v2 : ¬ p ∣ padicValNat 2 D := by
    intro hdvd
    have hp8 : p ∣ 8 := by
      have hrhs : p ∣ 2 * p * padicValNat 2 M := ⟨2 * padicValNat 2 M, by ring⟩
      rw [← hv2] at hrhs
      exact (Nat.dvd_add_right hdvd).mp hrhs
    have hle := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by exact hp8))
    omega
  have hset : D.primeFactors.filter (fun l => ¬ p ∣ padicValNat l D) = {2} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hpf, hnd⟩
      by_contra hl2
      have hlp : l.Prime := Nat.prime_of_mem_primeFactors hpf
      have : Fact l.Prime := ⟨hlp⟩
      have hl_not2 : ¬ l ∣ 2 ^ 8 := by
        intro h
        have := Nat.le_of_dvd (by decide) (hlp.dvd_of_dvd_pow h)
        have := hlp.two_le; omega
      have hval := congrArg (padicValNat l) hmul
      rw [padicValNat.mul (by positivity) hDpos.ne',
        padicValNat.eq_zero_of_not_dvd hl_not2, zero_add, padicValNat.pow] at hval
      exact hnd ⟨2 * padicValNat l M, by linarith⟩
    · rintro rfl
      exact ⟨h2_mem, hp_ndvd_v2⟩
  rw [hset, Finset.prod_singleton]


theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H2_R1_H2_R1.H1 := by
  refine ⟨BealModularity.cuspForm_Gamma0_two_weight_two_eq_zero, ?_, ?_⟩
  · intro A B C hABC hcop hA4 hB32
    have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
    exact ⟨BealGlobalSemistability.freyMinimal A B,
      BealGlobalSemistability.freyMinimal_Δ A B C hABC hA4 hB16,
      BealGlobalSemistability.freyMinimal_c4 A B hA4 hB16,
      BealTateNeronKodaira.freyMinimal_j_lowest_terms A B C hABC hcop hA4 hB32,
      fun l hl => BealGlobalSemistability.freyMinimal_globally_semistable A B C hABC hcop hA4 hB32 hl⟩
  · intro p a b c hp hp5 ha hb hc h2
    exact flt_serre_conductor_eq_two p a b c hp hp5 ha hb hc h2
