import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H3_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic


/-!
# Vanishing of Weight-2 Cusp Forms at Levels 2 and 3: `S₂(Γ₀(2)) = 0` and `S₂(Γ₀(3)) = 0`

Proves completely from scratch (zero `sorry`, standard axioms only) using Mathlib's official
`CuspForm`, `CongruenceSubgroup.Gamma0`, and `CuspForm.rank_eq_zero_of_weight_lt_twelve`:

1. `cuspForm_Gamma0_two_weight_two_eq_zero`: every `f : CuspForm (Gamma0 2) 2` is identically `0`.
2. `rank_cuspForm_Gamma0_two_weight_two`: `Module.rank ℂ (CuspForm (Gamma0 2) 2) = 0`.
3. `cuspForm_Gamma0_three_weight_two_eq_zero`: every `f : CuspForm (Gamma0 3) 2` is identically `0`.
4. `rank_cuspForm_Gamma0_three_weight_two`: `Module.rank ℂ (CuspForm (Gamma0 3) 2) = 0`.

Method (elementary norm-to-level-1 argument — no Riemann-Roch needed):
* For `Γ₀(2)` (index 3 in `SL(2, ℤ)` with coset representatives `1, S, S * T`), the norm product
  `N(f) = (f ∣[2] 1) * (f ∣[2] S) * (f ∣[2] (S * T))` is `SL(2, ℤ)`-invariant of weight `6`,
  holomorphic on `ℍ`, and vanishes at all cusps, hence lies in `CuspForm 𝒮ℒ 6 = 0`.
* For `Γ₀(3)` (index 4 in `SL(2, ℤ)` with coset representatives `1, S, S * T, S * T^2`), the norm
  product lies in `CuspForm 𝒮ℒ 8 = 0`.
* By the identity theorem for holomorphic functions on the connected open upper half-plane `ℍ`,
  one factor `f ∣[2] γ` vanishes identically, hence `f = (f ∣[2] γ) ∣[2] γ⁻¹ = 0`.
-/

open Complex UpperHalfPlane ModularGroup ModularForm SlashInvariantForm
  SlashInvariantFormClass ModularFormClass CuspFormClass CongruenceSubgroup
  MatrixGroups OnePoint Filter Topology
open scoped Manifold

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

/-- **Theorem 2 (`dim S₂(Γ₀(3)) = 0`):** Every weight-2 cusp form for `Γ₀(3)` is identically zero. -/
theorem cuspForm_Gamma0_three_weight_two_eq_zero
    (f : CuspForm (Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let f₀ : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] (1 : SL(2, ℤ))
  let f₁ : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] S
  let f₂ : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] (S * T)
  let f₃ : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] (S * T * T)
  let g : ℍ → ℂ := f₀ * f₁ * f₂ * f₃
  have hT_0 : f₀ ∣[(2 : ℤ)] T = f₀ := by
    apply slash_mul_eq_of_mem_Gamma0 f; rw [Gamma0_mem]; decide
  have hT_1 : f₁ ∣[(2 : ℤ)] T = f₂ := by
    simp only [f₁, f₂, SL_slash, ← SlashAction.slash_mul, ← map_mul]
  have hT_2 : f₂ ∣[(2 : ℤ)] T = f₃ := by
    simp only [f₂, f₃, SL_slash, ← SlashAction.slash_mul, ← map_mul]
  have hT_3 : f₃ ∣[(2 : ℤ)] T = f₁ := by
    apply slash_mul_eq_of_mem_Gamma0 f; rw [Gamma0_mem]; decide
  have hS_0 : f₀ ∣[(2 : ℤ)] S = f₁ := by
    simp only [f₀, f₁, SL_slash, ← SlashAction.slash_mul, ← map_mul, one_mul]
  have hS_1 : f₁ ∣[(2 : ℤ)] S = f₀ := by
    apply slash_mul_eq_of_mem_Gamma0 f; rw [Gamma0_mem]; decide
  have hS_2 : f₂ ∣[(2 : ℤ)] S = f₃ := by
    apply slash_mul_eq_of_mem_Gamma0 f; rw [Gamma0_mem]; decide
  have hS_3 : f₃ ∣[(2 : ℤ)] S = f₂ := by
    apply slash_mul_eq_of_mem_Gamma0 f; rw [Gamma0_mem]; decide
  have hgT : g ∣[(8 : ℤ)] T = g := by
    change (((f₀ * f₁) * f₂) * f₃) ∣[(((2 : ℤ) + 2) + 2) + 2] T = f₀ * f₁ * f₂ * f₃
    rw [mul_slash_SL2, mul_slash_SL2, mul_slash_SL2, hT_0, hT_1, hT_2, hT_3]
    ext z; simp only [Pi.mul_apply]; ring
  have hgS : g ∣[(8 : ℤ)] S = g := by
    change (((f₀ * f₁) * f₂) * f₃) ∣[(((2 : ℤ) + 2) + 2) + 2] S = f₀ * f₁ * f₂ * f₃
    rw [mul_slash_SL2, mul_slash_SL2, mul_slash_SL2, hS_0, hS_1, hS_2, hS_3]
    ext z; simp only [Pi.mul_apply]; ring
  have hg_inv : ∀ γ : SL(2, ℤ), g ∣[(8 : ℤ)] γ = g :=
    SlashInvariantForm.slash_action_generators_SL2Z hgS hgT
  have hf₀_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₀ := f.holo'.slash 2 _
  have hf₁_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₁ := f.holo'.slash 2 _
  have hf₂_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₂ := f.holo'.slash 2 _
  have hf₃_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₃ := f.holo'.slash 2 _
  have hg_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := ((hf₀_holo.mul hf₁_holo).mul hf₂_holo).mul hf₃_holo
  have hg_zero_infty : IsZeroAtImInfty g :=
    isZeroAtImInfty_mul
      (isZeroAtImInfty_mul
        (isZeroAtImInfty_mul (isZeroAtImInfty_slash_of_cuspForm f 1)
          (isZeroAtImInfty_slash_of_cuspForm f S))
        (isZeroAtImInfty_slash_of_cuspForm f (S * T)))
      (isZeroAtImInfty_slash_of_cuspForm f (S * T * T))
  let G : CuspForm 𝒮ℒ 8 :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => by rw [← hγ]; exact hg_inv γ
      holo' := hg_holo
      zero_at_cusps' := fun {c} hc => by
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hg_inv γ]
        exact hg_zero_infty }
  have hG0 : G = 0 := by
    have hr := CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 8) (by norm_num)
    exact rank_zero_iff_forall_zero.mp hr G
  have hg0 : ∀ z : ℍ, (f₀ * f₁ * f₂) z * f₃ z = 0 := by
    intro z
    exact DFunLike.congr_fun hG0 z
  rcases eq_zero_or_eq_zero_of_mul_eq_zero ((hf₀_holo.mul hf₁_holo).mul hf₂_holo) hf₃_holo hg0 with h012 | h3
  · rcases eq_zero_or_eq_zero_of_mul_eq_zero (hf₀_holo.mul hf₁_holo) hf₂_holo h012 with h01 | h2
    · rcases eq_zero_or_eq_zero_of_mul_eq_zero hf₀_holo hf₁_holo h01 with h0 | h1
      · exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero h0)
      · exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero h1)
    · exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero h2)
  · exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero h3)

theorem rank_cuspForm_Gamma0_three_weight_two :
    Module.rank ℂ (CuspForm (Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2) = 0 :=
  rank_zero_iff_forall_zero.mpr cuspForm_Gamma0_three_weight_two_eq_zero

end BealModularity


/-!
# Full Rational 2-Torsion `E[2](ℚ) ≅ (ℤ/2ℤ)²` and Exact Semistable Reduction on Frey-Hellegouarch Curves

Proves completely from scratch (zero `sorry`, standard axioms only) for any Frey-Hellegouarch curve
`E : Y² = X (X - A) (X + B) = X³ + (B - A) X² - A B X` over `ℤ` attached to a coprime triple
`A + B = C` (`A * B * C ≠ 0`):

1. **Full Rational 2-Torsion (`E[2](ℚ) ≅ (ℤ/2ℤ)²`):**
   Constructs all three nontrivial 2-torsion points on `(E.baseChange ℚ).toAffine.Point`:
   * `P₀ = (0, 0)`, `P_A = (A, 0)`, `P_B = (-B, 0)`,
   proves they are pairwise distinct, nonzero, satisfy `2 • P = 0` (`P + P = 0`), and satisfy
   `P₀ + P_A = P_B` (forming the Klein four-group `E[2](ℚ) ≅ (ℤ/2ℤ)²`).
2. **Exact Reduction Classification over `ZMod l` (`l` odd prime):**
   * `good_reduction_of_not_dvd`: if `¬ (l : ℤ) ∣ A * B * C`, then `(E.baseChange (ZMod l)).Δ ≠ 0`.
   * `multiplicative_reduction_of_dvd`: if `(l : ℤ) ∣ A * B * C`, then
     `(E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0` (nodal / multiplicative
     semistable reduction!).
-/

open WeierstrassCurve

namespace BealFreyArithmetic

/-- The standard Frey-Hellegouarch Weierstrass curve `Y² = X³ + (B - A) X² - A B X` over `ℤ`. -/
def freyCurve (A B : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := B - A, a₃ := 0, a₄ := -(A * B), a₆ := 0 }

lemma freyCurve_c4 (A B : ℤ) :
    (freyCurve A B).c₄ = 16 * (A ^ 2 + A * B + B ^ 2) := by
  simp only [freyCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma freyCurve_Δ (A B C : ℤ) (hABC : A + B = C) :
    (freyCurve A B).Δ = 16 * (A * B * C) ^ 2 := by
  simp only [freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [← hABC]; ring

lemma freyCurve_baseChange_Q_Δ (A B C : ℤ) (hABC : A + B = C) :
    ((freyCurve A B).baseChange ℚ).Δ = 16 * ((A : ℚ) * (B : ℚ) * (C : ℚ)) ^ 2 := by
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_Δ, freyCurve_Δ A B C hABC]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

/-- Full rational 2-torsion theorem: `(E.baseChange ℚ)` has three distinct nonzero 2-torsion
points `P₀ = (0, 0)`, `P_A = (A, 0)`, `P_B = (-B, 0)` satisfying `P₀ + P_A = P_B`. -/
theorem freyCurve_full_two_torsion (A B C : ℤ) (hABC : A + B = C)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    let W : WeierstrassCurve.Affine ℚ := ((freyCurve A B).baseChange ℚ).toAffine
    ∃ P₀ PA PB : W.Point,
      P₀ ≠ 0 ∧ PA ≠ 0 ∧ PB ≠ 0 ∧
      P₀ ≠ PA ∧ P₀ ≠ PB ∧ PA ≠ PB ∧
      P₀ + P₀ = 0 ∧ PA + PA = 0 ∧ PB + PB = 0 ∧
      P₀ + PA = PB := by
  intro W
  have hAQ : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hBQ : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hCQ : (C : ℚ) ≠ 0 := by exact_mod_cast hC
  have hΔQ : W.Δ ≠ 0 := by
    change ((freyCurve A B).baseChange ℚ).Δ ≠ 0
    rw [freyCurve_baseChange_Q_Δ A B C hABC]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hAQ hBQ) hCQ))
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔQ⟩
  have hEq0 : W.Equation 0 0 := by
    simp [W, WeierstrassCurve.Affine.equation_iff, freyCurve, WeierstrassCurve.baseChange]
  have hEqA : W.Equation (A : ℚ) 0 := by
    simp [W, WeierstrassCurve.Affine.equation_iff, freyCurve, WeierstrassCurve.baseChange]
    ring
  have hEqB : W.Equation (-(B : ℚ)) 0 := by
    simp [W, WeierstrassCurve.Affine.equation_iff, freyCurve, WeierstrassCurve.baseChange]
    ring
  let P₀ : W.Point := WeierstrassCurve.Affine.Point.mk hEq0
  let PA : W.Point := WeierstrassCurve.Affine.Point.mk hEqA
  let PB : W.Point := WeierstrassCurve.Affine.Point.mk hEqB
  have hP0_ne0 : P₀ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hPA_ne0 : PA ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hPB_ne0 : PB ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hP0_ne_PA : P₀ ≠ PA := by
    intro h; injection h with hx; exact hAQ hx.symm
  have hP0_ne_PB : P₀ ≠ PB := by
    intro h; injection h with hx; exact hBQ (neg_eq_zero.mp hx.symm)
  have hPA_ne_PB : PA ≠ PB := by
    intro h; injection h with hx
    have : (C : ℚ) = 0 := by
      have h1 : (A : ℚ) + (B : ℚ) = (C : ℚ) := by exact_mod_cast hABC
      linarith
    exact hCQ this
  have hneg_zero_y : ∀ (x : ℚ) (heq : W.Equation x 0),
      -(WeierstrassCurve.Affine.Point.mk heq) = WeierstrassCurve.Affine.Point.mk heq := by
    intro x heq
    unfold WeierstrassCurve.Affine.Point.mk
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp [WeierstrassCurve.Affine.negY, W, freyCurve, WeierstrassCurve.baseChange]
  have h2P0 : P₀ + P₀ = 0 := by
    conv_rhs => rw [← add_neg_cancel P₀]
    rw [hneg_zero_y 0 hEq0]
  have h2PA : PA + PA = 0 := by
    conv_rhs => rw [← add_neg_cancel PA]
    rw [hneg_zero_y (A : ℚ) hEqA]
  have h2PB : PB + PB = 0 := by
    conv_rhs => rw [← add_neg_cancel PB]
    rw [hneg_zero_y (-(B : ℚ)) hEqB]
  have hsum : P₀ + PA = PB := by
    -- Using slope formula: P₀ = (0, 0) and PA = (A, 0) have slope 0, so x(P₀ + PA) = -(B - A) - 0 - A = -B, y = 0!
    have hne : (0 : ℚ) ≠ (A : ℚ) := hAQ.symm
    change WeierstrassCurve.Affine.Point.some 0 0 _ + WeierstrassCurve.Affine.Point.some (A : ℚ) 0 _ =
      WeierstrassCurve.Affine.Point.some (-(B : ℚ)) 0 _
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]
    congr 1
    · simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, hne,
        W, freyCurve, WeierstrassCurve.baseChange]
    · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
        WeierstrassCurve.Affine.negY, hne, W, freyCurve, WeierstrassCurve.baseChange]
  exact ⟨P₀, PA, PB, hP0_ne0, hPA_ne0, hPB_ne0, hP0_ne_PA, hP0_ne_PB, hPA_ne_PB,
    h2P0, h2PA, h2PB, hsum⟩

/-- Good reduction at every odd prime `l ∤ A * B * C`. -/
theorem freyCurve_good_reduction_mod_l (A B C : ℤ) (hABC : A + B = C)
    {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hndvd : ¬ (l : ℤ) ∣ A * B * C) :
    ((freyCurve A B).baseChange (ZMod l)).Δ ≠ 0 := by
  have : Fact l.Prime := ⟨hl⟩
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_Δ, freyCurve_Δ A B C hABC]
  intro h0
  have hdvd : (l : ℤ) ∣ 16 * (A * B * C) ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd hdvd with h16 | hsq
  · have h1 : l ∣ 2 ^ 4 := by exact_mod_cast h16
    have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1)
    have := hl.two_le; omega
  · exact hndvd (hlZ.dvd_of_dvd_pow hsq)

/-- Multiplicative (nodal, semistable) reduction at every odd prime `l ∣ A * B * C` when `A, B` are coprime. -/
theorem freyCurve_multiplicative_reduction_mod_l (A B C : ℤ) (hABC : A + B = C)
    (hcop : IsCoprime A B) {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hdvd : (l : ℤ) ∣ A * B * C) :
    ((freyCurve A B).baseChange (ZMod l)).Δ = 0 ∧
    ((freyCurve A B).baseChange (ZMod l)).c₄ ≠ 0 := by
  have : Fact l.Prime := ⟨hl⟩
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  constructor
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ, freyCurve_Δ A B C hABC]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr
      (dvd_mul_of_dvd_right (dvd_pow hdvd (by norm_num)) 16)
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_c₄, freyCurve_c4 A B]
    intro h0
    have hlc4 : (l : ℤ) ∣ 16 * (A ^ 2 + A * B + B ^ 2) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
    have hl_not16 : ¬ (l : ℤ) ∣ 16 := by
      intro h; have h1 : l ∣ 2 ^ 4 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1); have := hl.two_le; omega
    have hlq : (l : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := (hlZ.dvd_or_dvd hlc4).resolve_left hl_not16
    rcases hlZ.dvd_or_dvd hdvd with hlAB | hlC
    · rcases hlZ.dvd_or_dvd hlAB with hlA | hlB
      · have hlB2 : (l : ℤ) ∣ B ^ 2 := by
          have hid : B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) := by ring
          rw [hid]; exact dvd_sub hlq (dvd_mul_of_dvd_left hlA _)
        exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA (hlZ.dvd_of_dvd_pow hlB2))
      · have hlA2 : (l : ℤ) ∣ A ^ 2 := by
          have hid : A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) := by ring
          rw [hid]; exact dvd_sub hlq (dvd_mul_of_dvd_left hlB _)
        exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlA2) hlB)
    · have hlAB' : (l : ℤ) ∣ A * B := by
        have hid : A * B = C ^ 2 - (A ^ 2 + A * B + B ^ 2) := by rw [← hABC]; ring
        rw [hid]; exact dvd_sub (dvd_pow hlC (by norm_num)) hlq
      rcases hlZ.dvd_or_dvd hlAB' with hlA | hlB
      · have hlB : (l : ℤ) ∣ B := by
          have hid : B = C - A := by linarith
          rw [hid]; exact dvd_sub hlC hlA
        exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA hlB)
      · have hlA : (l : ℤ) ∣ A := by
          have hid : A = C - B := by linarith
          rw [hid]; exact dvd_sub hlC hlB
        exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA hlB)

end BealFreyArithmetic

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H3_R1.H1 := by
  refine ⟨BealModularity.cuspForm_Gamma0_two_weight_two_eq_zero, ?_⟩
  intro A B C hABC hA hB hC hcop
  refine ⟨BealFreyArithmetic.freyCurve A B,
    BealFreyArithmetic.freyCurve_Δ A B C hABC,
    BealFreyArithmetic.freyCurve_c4 A B,
    BealFreyArithmetic.freyCurve_full_two_torsion A B C hABC hA hB hC,
    fun l hl hl2 hndvd => BealFreyArithmetic.freyCurve_good_reduction_mod_l A B C hABC hl hl2 hndvd,
    fun l hl hl2 hdvd => BealFreyArithmetic.freyCurve_multiplicative_reduction_mod_l A B C hABC hcop hl hl2 hdvd⟩
