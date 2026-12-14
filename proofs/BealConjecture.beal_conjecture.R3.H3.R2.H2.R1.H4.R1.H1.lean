import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H4_R1
import Mathlib

section ModularAndDM2Ram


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
# Complete Frey–Hellegouarch Elliptic Curve Suite for Generalized Fermat / Beal Signatures:
# Darmon–Merel `(p, p, 3)`, Darmon–Merel / Bennett–Skinner `(p, p, 4)` & `(p, p, 2)`, and Kraus `(3, 3, p)`

Proves completely from scratch (zero `sorry`, standard axioms only) on Mathlib's `WeierstrassCurve`:

1. **Darmon–Merel `(p, p, 3)` Frey Curve** (`U + V = w^3`, `IsCoprime U V`):
   `E_{DM3} : Y² = X³ - 3 w² X + 2 (U - V)`
   * `Δ = 2^8 * 3^3 * U * V` (pure `p`-th power away from `{2, 3}` when `U = u^p, V = v^p`!),
   * `c₄ = 2^4 * 3^2 * w²`,
   * Exact good reduction over `ZMod l` for every prime `l ≥ 5` with `l ∤ U * V`,
   * Exact nodal multiplicative semistable reduction (`Δ = 0 ∧ c₄ ≠ 0`) over `ZMod l` for every
     prime `l ≥ 5` with `l ∣ U * V`.

2. **Darmon–Merel / Bennett–Skinner `(p, p, 2)` & `(p, p, 4)` Frey Curve** (`U + V = w^2`, `IsCoprime U V`):
   `E_{DM2} : Y² = X³ - 2 w X² + U X`
   * `Δ = 2^6 * U² * V` (pure `p`-th power away from `2` when `U = u^p, V = v^p`!),
   * `c₄ = 16 * (U + 4 * V)`,
   * Explicit rational 2-torsion point `P₀ = (0, 0)` on `(E_{DM2}.baseChange ℚ).toAffine.Point`,
   * Exact good reduction over `ZMod l` for every odd prime `l ∤ U * V`,
   * Exact nodal multiplicative semistable reduction (`Δ = 0 ∧ c₄ ≠ 0`) over `ZMod l` for every
     odd prime `l ∣ U * V`.

3. **Kraus `(3, 3, p)` Frey Curve** (`a^3 + b^3 = C`, `IsCoprime a b`):
   `E_K : Y² = X³ + 3 a b X + (a^3 - b^3)`
   * `Δ = -2^4 * 3^3 * C²` (pure `p`-th power away from `{2, 3}` when `C = c^p`!),
   * `c₄ = -2^4 * 3^2 * a * b`,
   * Exact good reduction over `ZMod l` for every prime `l ≥ 5` with `l ∤ C`,
   * Exact nodal multiplicative semistable reduction (`Δ = 0 ∧ c₄ ≠ 0`) over `ZMod l` for every
     prime `l ≥ 5` with `l ∣ C`.
-/

open WeierstrassCurve

namespace BealGeneralizedFrey

private lemma prime_not_dvd_two_three_pow {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3)
    (a b : ℕ) : ¬ (l : ℤ) ∣ (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
  intro hdvd
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd hdvd with h2 | h3
  · have h1 : l ∣ 2 ^ a := by exact_mod_cast h2
    have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1)
    have := hl.two_le; omega
  · have h1 : l ∣ 3 ^ b := by exact_mod_cast h3
    have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1)
    have := hl.two_le; omega

private lemma prime_not_dvd_two_pow {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (a : ℕ) :
    ¬ (l : ℤ) ∣ (2 : ℤ) ^ a := by
  intro hdvd
  have h1 : l ∣ 2 ^ a := by exact_mod_cast hdvd
  have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1)
  have := hl.two_le; omega

/-! ### 1. Darmon–Merel `(p, p, 3)` Frey Curve `Y² = X³ - 3 w² X + 2 (U - V)` -/

def darmonMerel3Curve (U V w : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * w ^ 2, a₆ := 2 * (U - V) }

lemma darmonMerel3_c4 (U V w : ℤ) :
    (darmonMerel3Curve U V w).c₄ = 144 * w ^ 2 := by
  simp only [darmonMerel3Curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma darmonMerel3_Δ (U V w : ℤ) (hEq : U + V = w ^ 3) :
    (darmonMerel3Curve U V w).Δ = 6912 * U * V := by
  have hΔ : (darmonMerel3Curve U V w).Δ = 1728 * (w ^ 3) ^ 2 - 1728 * (U - V) ^ 2 := by
    simp only [darmonMerel3Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ, ← hEq]; ring

theorem darmonMerel3_good_mod_l (U V w : ℤ) (hEq : U + V = w ^ 3)
    {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3) (hndvd : ¬ (l : ℤ) ∣ U * V) :
    ((darmonMerel3Curve U V w).baseChange (ZMod l)).Δ ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_Δ, darmonMerel3_Δ U V w hEq]
  intro h0
  have hdvd : (l : ℤ) ∣ (2 : ℤ) ^ 8 * (3 : ℤ) ^ 3 * (U * V) := by
    have h1 : (l : ℤ) ∣ 6912 * U * V := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
    convert h1 using 1; ring
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd hdvd with hc | huv
  · exact prime_not_dvd_two_three_pow hl hl2 hl3 8 3 hc
  · exact hndvd huv

theorem darmonMerel3_multiplicative_mod_l (U V w : ℤ) (hEq : U + V = w ^ 3)
    (hcop : IsCoprime U V) {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3)
    (hdvd : (l : ℤ) ∣ U * V) :
    ((darmonMerel3Curve U V w).baseChange (ZMod l)).Δ = 0 ∧
    ((darmonMerel3Curve U V w).baseChange (ZMod l)).c₄ ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  constructor
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ, darmonMerel3_Δ U V w hEq]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr
    have : 6912 * U * V = 6912 * (U * V) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hdvd 6912
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_c₄, darmonMerel3_c4 U V w]
    intro h0
    have hlc4 : (l : ℤ) ∣ (2 : ℤ) ^ 4 * (3 : ℤ) ^ 2 * w ^ 2 := by
      have h1 : (l : ℤ) ∣ 144 * w ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
      convert h1 using 1; ring
    have hlw2 : (l : ℤ) ∣ w ^ 2 :=
      (hlZ.dvd_or_dvd hlc4).resolve_left (prime_not_dvd_two_three_pow hl hl2 hl3 4 2)
    have hlw : (l : ℤ) ∣ w := hlZ.dvd_of_dvd_pow hlw2
    have hlUV_sum : (l : ℤ) ∣ U + V := by rw [hEq]; exact dvd_pow hlw (by norm_num)
    rcases hlZ.dvd_or_dvd hdvd with hlU | hlV
    · have hlV : (l : ℤ) ∣ V := by
        have : V = (U + V) - U := by ring
        rw [this]; exact dvd_sub hlUV_sum hlU
      exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlU hlV)
    · have hlU : (l : ℤ) ∣ U := by
        have : U = (U + V) - V := by ring
        rw [this]; exact dvd_sub hlUV_sum hlV
      exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlU hlV)

/-! ### 2. Darmon–Merel / Bennett–Skinner `(p, p, 2)` & `(p, p, 4)` Frey Curve `Y² = X³ - 2 w X² + U X` -/

def darmonMerel2Curve (U w : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := -2 * w, a₃ := 0, a₄ := U, a₆ := 0 }

lemma darmonMerel2_c4 (U V w : ℤ) (hEq : U + V = w ^ 2) :
    (darmonMerel2Curve U w).c₄ = 16 * (U + 4 * V) := by
  simp only [darmonMerel2Curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hw2 : w ^ 2 = U + V := hEq.symm
  calc (0 ^ 2 + 4 * (-2 * w)) ^ 2 - 24 * (2 * U + 0 * 0) = 64 * w ^ 2 - 48 * U := by ring
    _ = 64 * (U + V) - 48 * U := by rw [hw2]
    _ = 16 * (U + 4 * V) := by ring

lemma darmonMerel2_Δ (U V w : ℤ) (hEq : U + V = w ^ 2) :
    (darmonMerel2Curve U w).Δ = 64 * U ^ 2 * V := by
  simp only [darmonMerel2Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hw2 : w ^ 2 = U + V := hEq.symm
  calc -(0 ^ 2 + 4 * (-2 * w)) ^ 2 * (0 ^ 2 * 0 + 4 * (-2 * w) * 0 - 0 * 0 * U + (-2 * w) * 0 ^ 2 - U ^ 2) -
      8 * (2 * U + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 +
      9 * (0 ^ 2 + 4 * (-2 * w)) * (2 * U + 0 * 0) * (0 ^ 2 + 4 * 0)
      = 64 * U ^ 2 * (w ^ 2 - U) := by ring
    _ = 64 * U ^ 2 * (U + V - U) := by rw [hw2]
    _ = 64 * U ^ 2 * V := by ring

/-- Rational 2-torsion point `P₀ = (0, 0)` on `darmonMerel2Curve`. -/
theorem darmonMerel2_two_torsion (U V w : ℤ) (hEq : U + V = w ^ 2) (hU : U ≠ 0) (hV : V ≠ 0) :
    let W : WeierstrassCurve.Affine ℚ := ((darmonMerel2Curve U w).baseChange ℚ).toAffine
    ∃ P₀ : W.Point, P₀ ≠ 0 ∧ P₀ + P₀ = 0 := by
  intro W
  have hUQ : (U : ℚ) ≠ 0 := by exact_mod_cast hU
  have hVQ : (V : ℚ) ≠ 0 := by exact_mod_cast hV
  have hΔQ : W.Δ ≠ 0 := by
    change ((darmonMerel2Curve U w).baseChange ℚ).Δ ≠ 0
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ, darmonMerel2_Δ U V w hEq]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hUQ)) hVQ
  haveI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔQ⟩
  have hEq0 : W.Equation 0 0 := by
    simp [W, WeierstrassCurve.Affine.equation_iff, darmonMerel2Curve, WeierstrassCurve.baseChange]
  let P₀ : W.Point := WeierstrassCurve.Affine.Point.mk hEq0
  refine ⟨P₀, WeierstrassCurve.Affine.Point.some_ne_zero _, ?_⟩
  have hneg : -P₀ = P₀ := by
    unfold P₀ WeierstrassCurve.Affine.Point.mk
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp [WeierstrassCurve.Affine.negY, W, darmonMerel2Curve, WeierstrassCurve.baseChange]
  conv_rhs => rw [← add_neg_cancel P₀]
  rw [hneg]

theorem darmonMerel2_good_mod_l (U V w : ℤ) (hEq : U + V = w ^ 2)
    {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hndvd : ¬ (l : ℤ) ∣ U * V) :
    ((darmonMerel2Curve U w).baseChange (ZMod l)).Δ ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_Δ, darmonMerel2_Δ U V w hEq]
  intro h0
  have hdvd : (l : ℤ) ∣ (2 : ℤ) ^ 6 * (U ^ 2 * V) := by
    have h1 : (l : ℤ) ∣ 64 * U ^ 2 * V := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
    convert h1 using 1; ring
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd hdvd with h2 | huv
  · exact prime_not_dvd_two_pow hl hl2 6 h2
  · rcases hlZ.dvd_or_dvd huv with hU2 | hV
    · exact hndvd (dvd_mul_of_dvd_left (hlZ.dvd_of_dvd_pow hU2) V)
    · exact hndvd (dvd_mul_of_dvd_right hV U)

theorem darmonMerel2_multiplicative_mod_l (U V w : ℤ) (hEq : U + V = w ^ 2)
    (hcop : IsCoprime U V) {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hdvd : (l : ℤ) ∣ U * V) :
    ((darmonMerel2Curve U w).baseChange (ZMod l)).Δ = 0 ∧
    ((darmonMerel2Curve U w).baseChange (ZMod l)).c₄ ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  constructor
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ, darmonMerel2_Δ U V w hEq]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr
    have : 64 * U ^ 2 * V = 64 * U * (U * V) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hdvd (64 * U)
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_c₄, darmonMerel2_c4 U V w hEq]
    intro h0
    have hlc4 : (l : ℤ) ∣ (2 : ℤ) ^ 4 * (U + 4 * V) := by
      have h1 : (l : ℤ) ∣ 16 * (U + 4 * V) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
      convert h1 using 1; ring
    have hllin : (l : ℤ) ∣ U + 4 * V :=
      (hlZ.dvd_or_dvd hlc4).resolve_left (prime_not_dvd_two_pow hl hl2 4)
    rcases hlZ.dvd_or_dvd hdvd with hlU | hlV
    · have hl4V : (l : ℤ) ∣ (2 : ℤ) ^ 2 * V := by
        have : (2 : ℤ) ^ 2 * V = (U + 4 * V) - U := by ring
        rw [this]; exact dvd_sub hllin hlU
      have hlV : (l : ℤ) ∣ V :=
        (hlZ.dvd_or_dvd hl4V).resolve_left (prime_not_dvd_two_pow hl hl2 2)
      exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlU hlV)
    · have hlU : (l : ℤ) ∣ U := by
        have : U = (U + 4 * V) - 4 * V := by ring
        rw [this]; exact dvd_sub hllin (dvd_mul_of_dvd_right hlV 4)
      exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlU hlV)

/-! ### 3. Kraus `(3, 3, p)` Frey Curve `Y² = X³ + 3 a b X + (a³ - b³)` -/

def kraus33Curve (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 3 * a * b, a₆ := a ^ 3 - b ^ 3 }

lemma kraus33_c4 (a b : ℤ) :
    (kraus33Curve a b).c₄ = -(144 * a * b) := by
  simp only [kraus33Curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma kraus33_Δ (a b C : ℤ) (hEq : a ^ 3 + b ^ 3 = C) :
    (kraus33Curve a b).Δ = -(432 * C ^ 2) := by
  simp only [kraus33Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [← hEq]; ring

theorem kraus33_good_mod_l (a b C : ℤ) (hEq : a ^ 3 + b ^ 3 = C)
    {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3) (hndvd : ¬ (l : ℤ) ∣ C) :
    ((kraus33Curve a b).baseChange (ZMod l)).Δ ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_Δ, kraus33_Δ a b C hEq]
  intro h0
  have hdvd : (l : ℤ) ∣ (2 : ℤ) ^ 4 * (3 : ℤ) ^ 3 * C ^ 2 := by
    have h1 : (l : ℤ) ∣ -(432 * C ^ 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
    have h2 : (l : ℤ) ∣ 432 * C ^ 2 := dvd_neg.mp h1
    convert h2 using 1; ring
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd hdvd with hc | hC2
  · exact prime_not_dvd_two_three_pow hl hl2 hl3 4 3 hc
  · exact hndvd (hlZ.dvd_of_dvd_pow hC2)

theorem kraus33_multiplicative_mod_l (a b C : ℤ) (hEq : a ^ 3 + b ^ 3 = C)
    (hcop : IsCoprime a b) {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3)
    (hdvd : (l : ℤ) ∣ C) :
    ((kraus33Curve a b).baseChange (ZMod l)).Δ = 0 ∧
    ((kraus33Curve a b).baseChange (ZMod l)).c₄ ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  constructor
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ, kraus33_Δ a b C hEq]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_pow hdvd (by norm_num)) 432)
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_c₄, kraus33_c4 a b]
    intro h0
    have hlc4 : (l : ℤ) ∣ (2 : ℤ) ^ 4 * (3 : ℤ) ^ 2 * (a * b) := by
      have h1 : (l : ℤ) ∣ -(144 * a * b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
      have h2 : (l : ℤ) ∣ 144 * a * b := dvd_neg.mp h1
      convert h2 using 1; ring
    have hlab : (l : ℤ) ∣ a * b :=
      (hlZ.dvd_or_dvd hlc4).resolve_left (prime_not_dvd_two_three_pow hl hl2 hl3 4 2)
    have hlsum : (l : ℤ) ∣ a ^ 3 + b ^ 3 := by rwa [hEq]
    rcases hlZ.dvd_or_dvd hlab with hla | hlb
    · have hlb3 : (l : ℤ) ∣ b ^ 3 := by
        have : b ^ 3 = (a ^ 3 + b ^ 3) - a ^ 3 := by ring
        rw [this]; exact dvd_sub hlsum (dvd_pow hla (by norm_num))
      exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hla (hlZ.dvd_of_dvd_pow hlb3))
    · have hla3 : (l : ℤ) ∣ a ^ 3 := by
        have : a ^ 3 = (a ^ 3 + b ^ 3) - b ^ 3 := by ring
        rw [this]; exact dvd_sub hlsum (dvd_pow hlb (by norm_num))
      exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hla3) hlb)

end BealGeneralizedFrey

end ModularAndDM2Ram

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H4_R1.H1 := by
  refine ⟨BealModularity.cuspForm_Gamma0_two_weight_two_eq_zero,
    BealModularity.cuspForm_Gamma0_three_weight_two_eq_zero, ?_⟩
  intro U V w hEq hU hV hcop
  exact ⟨BealGeneralizedFrey.darmonMerel2_Δ U V w hEq,
    BealGeneralizedFrey.darmonMerel2_c4 U V w hEq,
    BealGeneralizedFrey.darmonMerel2_two_torsion U V w hEq hU hV,
    fun l hl hl2 hndvd => BealGeneralizedFrey.darmonMerel2_good_mod_l U V w hEq hl hl2 hndvd,
    fun l hl hl2 hdvd => BealGeneralizedFrey.darmonMerel2_multiplicative_mod_l U V w hEq hcop hl hl2 hdvd⟩
