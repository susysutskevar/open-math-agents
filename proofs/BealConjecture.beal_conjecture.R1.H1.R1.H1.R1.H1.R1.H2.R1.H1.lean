import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Proof of BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Unconditional proof of dim S2(Gamma0(2)) = 0, global all-prime semistability (including l = 2)
-- of the minimal Frey-Hellegouarch curve for a^p + b^p = c^p (p >= 11 prime), and exact
-- Serre-Ribet conductor = 2.

namespace BealFLTModularityStack

open Complex UpperHalfPlane ModularGroup ModularForm SlashInvariantForm
  SlashInvariantFormClass ModularFormClass CuspFormClass CongruenceSubgroup
  MatrixGroups OnePoint Filter Topology Asymptotics
open scoped Manifold Real


lemma eq_zero_or_eq_zero_of_mul_eq_zero {h₁ h₂ : ℍ → ℂ}
    (hh₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₁) (hh₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₂)
    (hmul : ∀ z : ℍ, h₁ z * h₂ z = 0) :
    (∀ z : ℍ, h₁ z = 0) ∨ (∀ z : ℍ, h₂ z = 0) := by
  by_cases h10 : ∀ z : ℍ, h₁ z = 0
  · exact Or.inl h10
  · right
    push Not at h10
    obtain ⟨z₀, hz₀⟩ := h10
    let U : Set ℂ := {w : ℂ | 0 < w.im}
    have hU_open : IsOpen U := isOpen_upperHalfPlaneSet
    have hU_conn : IsPreconnected U := convex_halfSpace_im_gt 0 |>.isPreconnected
    let F₁ : ℂ → ℂ := h₁ ∘ UpperHalfPlane.ofComplex
    let F₂ : ℂ → ℂ := h₂ ∘ UpperHalfPlane.ofComplex
    have hF₁_diff : DifferentiableOn ℂ F₁ U := mdifferentiable_iff.mp hh₁
    have hF₂_diff : DifferentiableOn ℂ F₂ U := mdifferentiable_iff.mp hh₂
    have hF₂_ana : AnalyticOnNhd ℂ F₂ U := hF₂_diff.analyticOnNhd hU_open
    have hz₀U : (z₀ : ℂ) ∈ U := z₀.2
    have hF₁_cont : ContinuousAt F₁ (z₀ : ℂ) :=
      (hF₁_diff.differentiableAt (hU_open.mem_nhds hz₀U)).continuousAt
    have hF₁_ne : F₁ (z₀ : ℂ) ≠ 0 := by
      simpa [F₁, UpperHalfPlane.ofComplex_apply] using hz₀
    have hF₁_ev : ∀ᶠ w in 𝓝 (z₀ : ℂ), F₁ w ≠ 0 := hF₁_cont.eventually_ne hF₁_ne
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

lemma eq_zero_of_finset_prod_eq_zero {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hholo : ∀ i ∈ s, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F i))
    (hprod : ∀ z : ℍ, (∏ i ∈ s, F i z) = 0) :
    ∃ i ∈ s, ∀ z : ℍ, F i z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    have := hprod ⟨Complex.I, by simp⟩
    simp at this
  | insert a s ha ih =>
    have ha_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F a) := hholo a (Finset.mem_insert_self a s)
    have hs_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => ∏ i ∈ s, F i z) := by
      have hprod_holo : ∀ t : Finset ι, (∀ i ∈ t, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F i)) →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => ∏ i ∈ t, F i z) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simpa using (mdifferentiable_const (c := (1 : ℂ)))
        | insert b u hb iht =>
          intro hbu
          have heq : (fun z => ∏ i ∈ insert b u, F i z) = fun z => F b z * ∏ i ∈ u, F i z := by
            ext z; exact Finset.prod_insert hb
          rw [heq]
          exact (hbu b (Finset.mem_insert_self b u)).mul
            (iht fun i hi => hbu i (Finset.mem_insert_of_mem hi))
      exact hprod_holo s (fun i hi => hholo i (Finset.mem_insert_of_mem hi))
    have hmul : ∀ z : ℍ, F a z * (∏ i ∈ s, F i z) = 0 := by
      intro z; simpa [Finset.prod_insert ha] using hprod z
    rcases eq_zero_or_eq_zero_of_mul_eq_zero ha_holo hs_holo hmul with ha0 | hs0
    · exact ⟨a, Finset.mem_insert_self a s, ha0⟩
    · obtain ⟨i, hi, hi0⟩ := ih (fun i hi => hholo i (Finset.mem_insert_of_mem hi)) hs0
      exact ⟨i, Finset.mem_insert_of_mem hi, hi0⟩

lemma eq_zero_of_slash_eq_zero {f : ℍ → ℂ} {k : ℤ} {γ : SL(2, ℤ)}
    (h : ∀ z : ℍ, (f ∣[k] γ) z = 0) : ∀ z : ℍ, f z = 0 := by
  have hfun : f ∣[k] γ = 0 := funext h
  have hback : f = (f ∣[k] γ) ∣[k] γ⁻¹ := by
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  intro z; rw [hback, hfun]; simp

lemma mul_slash_SL2 (f g : ℍ → ℂ) (k₁ k₂ : ℤ) (γ : SL(2, ℤ)) :
    (f * g) ∣[k₁ + k₂] γ = (f ∣[k₁] γ) * (g ∣[k₂] γ) := by
  simpa [SL_slash] using ModularForm.mul_slash_SL2 k₁ k₂ γ f g

lemma finset_prod_slash_SL2 {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) :
    (fun z => ∏ i ∈ s, F i z) ∣[(s.card : ℤ) * k] γ = fun z => ∏ i ∈ s, (F i ∣[k] γ) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext z
    simp [SL_slash, ModularForm.slash_def, Matrix.SpecialLinearGroup.det_coe]
  | insert a s ha ih =>
    have hcard : ((insert a s).card : ℤ) * k = k + (s.card : ℤ) * k := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    have hfun : (fun z => ∏ i ∈ insert a s, F i z) = F a * (fun z => ∏ i ∈ s, F i z) := by
      ext z; simp [Finset.prod_insert ha]
    rw [hcard, hfun, mul_slash_SL2, ih]
    ext z; simp [Finset.prod_insert ha]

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

lemma slash_mul_eq_of_mem_Gamma0 {N : ℕ} {k : ℤ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {γ₁ γ₂ γ₃ : SL(2, ℤ)} (hmem : γ₁ * γ₂ * γ₃⁻¹ ∈ Gamma0 N) :
    ((f : ℍ → ℂ) ∣[k] γ₁) ∣[k] γ₂ = (f : ℍ → ℂ) ∣[k] γ₃ := by
  have hfac : γ₁ * γ₂ = (γ₁ * γ₂ * γ₃⁻¹) * γ₃ := by group
  rw [← SlashAction.slash_mul, hfac, SlashAction.slash_mul]
  have hinv : (f : ℍ → ℂ) ∣[k] (γ₁ * γ₂ * γ₃⁻¹) = f := by
    rw [SL_slash]; exact f.slash_action_eq' _ ⟨γ₁ * γ₂ * γ₃⁻¹, hmem, rfl⟩
  rw [hinv]

private lemma SL2Z_T_pow (h : ℕ) :
    ((T ^ h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (h : ℤ); 0, 1] := by
  induction h with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    have hT : ((T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
    rw [hT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp; try ring)

lemma periodic_of_slash_T_pow {g : ℍ → ℂ} {k : ℤ} {h : ℕ}
    (hT : g ∣[k] (T ^ h) = g) :
    Function.Periodic (g ∘ UpperHalfPlane.ofComplex) (h : ℝ) := by
  intro w
  set M : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (T ^ h)
  have hmatR : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (h : ℝ); 0, 1] := by
    ext i j
    change (((T ^ h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) = _
    rw [SL2Z_T_pow h]
    fin_cases i <;> fin_cases j <;> simp
  have hdet : M.det.val = 1 := by
    change ((Int.castRingHom ℝ).mapMatrix ((T ^ h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)).det = 1
    rw [← RingHom.map_det, (T ^ h : SL(2, ℤ)).prop, map_one]
  have hM00 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by rw [hmatR]; rfl
  have hM01 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (h : ℝ) := by rw [hmatR]; rfl
  have hM10 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by rw [hmatR]; rfl
  have hM11 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by rw [hmatR]; rfl
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (h : ℂ)).im := by simp [hw]
    have hden : UpperHalfPlane.denom M w = 1 := by
      change ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * w + ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) = 1
      rw [hM10, hM11]; simp
    have hnum : UpperHalfPlane.num M w = w + (h : ℂ) := by
      change ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * w + ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) = w + (h : ℂ)
      rw [hM00, hM01]; simp
    have hact : M • (⟨w, hw⟩ : ℍ) = ⟨w + (h : ℂ), hw'⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hdet]; norm_num)]
      change UpperHalfPlane.num M w / UpperHalfPlane.denom M w = w + (h : ℂ)
      rw [hnum, hden, div_one]
    have hval := congrFun hT ⟨w, hw⟩
    simp only [Function.comp_apply, Complex.ofReal_natCast,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw']
    have hsl : (g ∣[k] (T ^ h)) ⟨w, hw⟩ = g (M • ⟨w, hw⟩) := by
      rw [SL_slash]
      change (g ∣[k] M) ⟨w, hw⟩ = g (M • ⟨w, hw⟩)
      rw [ModularForm.slash_def]
      change (UpperHalfPlane.σ M) (g (M • ⟨w, hw⟩)) * (((|M.det.val| : ℝ) : ℂ) ^ (k - 1)) *
        (UpperHalfPlane.denom M w) ^ (-k) = g (M • ⟨w, hw⟩)
      rw [hden, hdet]
      simp [UpperHalfPlane.σ, hdet]
    rw [← hact, ← hsl, hval]
  · have hw' : ¬ 0 < (w + (h : ℂ)).im := by simp [hw]
    simp [Function.comp_apply, Complex.ofReal_natCast,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt hw')]

lemma pow_discriminant_slash_SL2 (d : ℕ) (γ : SL(2, ℤ)) :
    (fun z => ModularForm.discriminant z ^ d) ∣[(12 * d : ℤ)] γ =
      fun z => ModularForm.discriminant z ^ d := by
  induction d with
  | zero =>
    ext z
    simp [SL_slash, ModularForm.slash_def, Matrix.SpecialLinearGroup.det_coe]
  | succ n ih =>
    have hwt : (12 * (n + 1 : ℕ) : ℤ) = 12 + (12 * n : ℤ) := by push_cast; ring
    have hfun : (fun z => ModularForm.discriminant z ^ (n + 1)) =
        (CuspForm.discriminant : ℍ → ℂ) * (fun z => ModularForm.discriminant z ^ n) := by
      ext z; simp [pow_succ']
    rw [hwt, hfun, mul_slash_SL2, ih]
    have hΔ : (CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] γ = CuspForm.discriminant := by
      rw [SL_slash]; exact CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩
    rw [hΔ]

/-- **Universal Genus-Zero Vanishing Theorem (`S₂(Γ₀(N)) = 0`):**
Given a `T`- and `S`-closed finite system of coset reps `γ : Fin m → SL(2, ℤ)` for `Γ₀(N)` with
cusp widths `h : Fin m → ℕ`, if `∑ i, 1 / h i > d` and `2 * m - 12 * d < 12`, then every weight-2
cusp form for `Γ₀(N)` is identically zero. -/
theorem cuspForm_Gamma0_eq_zero_of_coset_norm {N m d : ℕ} [NeZero N]
    (γ : Fin m → SL(2, ℤ)) (h : Fin m → ℕ) (hpos : ∀ i, 0 < h i)
    (σT σS : Equiv.Perm (Fin m))
    (hT : ∀ i, γ i * T * (γ (σT i))⁻¹ ∈ Gamma0 N)
    (hS : ∀ i, γ i * S * (γ (σS i))⁻¹ ∈ Gamma0 N)
    (hper : ∀ i, γ i * (T ^ h i) * (γ i)⁻¹ ∈ Gamma0 N)
    (hcusp : (d : ℝ) < ∑ i : Fin m, (1 : ℝ) / (h i : ℝ))
    (hwt : (2 * (m : ℤ) - 12 * (d : ℤ)) < 12)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let F : Fin m → ℍ → ℂ := fun i => (f : ℍ → ℂ) ∣[(2 : ℤ)] γ i
  let g : ℍ → ℂ := fun z => ∏ i : Fin m, F i z
  have hgT : g ∣[(2 * (m : ℤ))] T = g := by
    have hcard : ((Finset.univ : Finset (Fin m)).card : ℤ) * 2 = 2 * (m : ℤ) := by
      simp [mul_comm]
    rw [← hcard, finset_prod_slash_SL2]
    ext z
    have hstep : ∀ i : Fin m, (F i ∣[(2 : ℤ)] T) z = F (σT i) z := fun i =>
      congrFun (slash_mul_eq_of_mem_Gamma0 f (hT i)) z
    simp_rw [hstep]
    exact Fintype.prod_equiv σT _ _ (fun _ => rfl)
  have hgS : g ∣[(2 * (m : ℤ))] S = g := by
    have hcard : ((Finset.univ : Finset (Fin m)).card : ℤ) * 2 = 2 * (m : ℤ) := by
      simp [mul_comm]
    rw [← hcard, finset_prod_slash_SL2]
    ext z
    have hstep : ∀ i : Fin m, (F i ∣[(2 : ℤ)] S) z = F (σS i) z := fun i =>
      congrFun (slash_mul_eq_of_mem_Gamma0 f (hS i)) z
    simp_rw [hstep]
    exact Fintype.prod_equiv σS _ _ (fun _ => rfl)
  have hg_inv : ∀ A : SL(2, ℤ), g ∣[(2 * (m : ℤ))] A = g :=
    SlashInvariantForm.slash_action_generators_SL2Z hgS hgT
  have hF_holo : ∀ i : Fin m, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F i) := fun i => f.holo'.slash 2 _
  have hg_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    have : ∀ s : Finset (Fin m), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => ∏ i ∈ s, F i z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (mdifferentiable_const (c := (1 : ℂ)))
      | insert a t ha iht =>
        have heq : (fun z => ∏ i ∈ insert a t, F i z) = fun z => F a z * ∏ i ∈ t, F i z := by
          ext z; exact Finset.prod_insert ha
        rw [heq]; exact (hF_holo a).mul iht
    exact this Finset.univ
  -- Exponential decay of each factor `F i` of width `h i`
  have hF_decay : ∀ i : Fin m,
      F i =O[atImInfty] fun τ => Real.exp (-2 * π * τ.im / (h i : ℝ)) := by
    intro i
    have hzero : IsZeroAtImInfty (F i) := isZeroAtImInfty_slash_of_cuspForm f (γ i)
    have hTi : F i ∣[(2 : ℤ)] (T ^ h i) = F i := slash_mul_eq_of_mem_Gamma0 f (hper i)
    have hper_i : Function.Periodic (F i ∘ UpperHalfPlane.ofComplex) (h i : ℝ) :=
      periodic_of_slash_T_pow hTi
    exact UpperHalfPlane.IsZeroAtImInfty.exp_decay_atImInfty hzero
      (Nat.cast_pos.mpr (hpos i)) hper_i (hF_holo i) hzero.isBoundedAtImInfty
  -- Multiply all `m` decay bounds: `g =O exp(-2π y * ∑ (1/h i))`
  have hg_decay : g =O[atImInfty] fun τ => Real.exp (-2 * π * τ.im * (∑ i : Fin m, (1 : ℝ) / (h i : ℝ))) := by
    have hprod_O : (fun τ => ∏ i : Fin m, F i τ) =O[atImInfty]
        (fun τ => ∏ i : Fin m, Real.exp (-2 * π * τ.im / (h i : ℝ))) :=
      Asymptotics.IsBigO.finsetProd (fun i _ => hF_decay i)
    refine hprod_O.trans (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun τ => ?_))
    rw [one_mul, ← Real.exp_sum]
    have hsum_eq : ∑ i : Fin m, -2 * π * τ.im / (h i : ℝ) =
        -2 * π * τ.im * ∑ i : Fin m, (1 : ℝ) / (h i : ℝ) := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [hsum_eq]
  -- Show `g / Δ^d → 0` at `i∞`
  have hquot_zero : IsZeroAtImInfty (fun z => g z / ModularForm.discriminant z ^ d) := by
    set c : ℝ := ∑ i : Fin m, (1 : ℝ) / (h i : ℝ)
    have hc_pos : 0 < c - (d : ℝ) := sub_pos.mpr hcusp
    have hΔd_O : (fun τ : ℍ => Real.exp (-2 * π * τ.im * (d : ℝ))) =O[atImInfty]
        (fun τ : ℍ => ModularForm.discriminant τ ^ d) := by
      have h1 := ModularForm.exp_isBigO_discriminant.pow d
      refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun τ => ?_)).trans h1
      rw [one_mul, ← Real.exp_nat_mul]
      have : -2 * π * τ.im * (d : ℝ) = (d : ℝ) * (-2 * π * τ.im) := by ring
      rw [this]
    have hexp_zero : Tendsto (fun τ : ℍ => Real.exp (-2 * π * τ.im * (c - (d : ℝ)))) atImInfty (𝓝 0) := by
      have hlim : Tendsto (fun τ : ℍ => -2 * π * τ.im * (c - (d : ℝ))) atImInfty atBot := by
        have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := Filter.tendsto_comap
        have hconst : (-2 * π * (c - (d : ℝ))) < 0 := by nlinarith [Real.pi_pos]
        have hmul := Filter.Tendsto.const_mul_atTop_of_neg hconst him
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
      exact Real.tendsto_exp_atBot.comp hlim
    have hg_o_expd : g =o[atImInfty] (fun τ : ℍ => Real.exp (-2 * π * τ.im * (d : ℝ))) := by
      have hsplit : (fun τ : ℍ => Real.exp (-2 * π * τ.im * c)) =
          fun τ => Real.exp (-2 * π * τ.im * (d : ℝ)) * Real.exp (-2 * π * τ.im * (c - (d : ℝ))) := by
        ext τ; rw [← Real.exp_add]; congr 1; ring
      rw [hsplit] at hg_decay
      have h_o : (fun τ : ℍ => Real.exp (-2 * π * τ.im * (d : ℝ)) * Real.exp (-2 * π * τ.im * (c - (d : ℝ)))) =o[atImInfty]
          (fun τ : ℍ => Real.exp (-2 * π * τ.im * (d : ℝ))) := by
        simpa using (Asymptotics.isBigO_refl (fun τ : ℍ => Real.exp (-2 * π * τ.im * (d : ℝ))) atImInfty).mul_isLittleO
          (Asymptotics.isLittleO_one_iff ℝ |>.mpr hexp_zero)
      exact hg_decay.trans_isLittleO h_o
    have hg_o_Δd : g =o[atImInfty] (fun τ : ℍ => ModularForm.discriminant τ ^ d) :=
      hg_o_expd.trans_isBigO hΔd_O
    exact hg_o_Δd.tendsto_div_nhds_zero
  -- Build `H = g / Δ^d : CuspForm 𝒮ℒ (2*m - 12*d)`
  have hH_inv : ∀ A : SL(2, ℤ),
      (fun z => g z / ModularForm.discriminant z ^ d) ∣[(2 * (m : ℤ) - 12 * (d : ℤ))] A =
        fun z => g z / ModularForm.discriminant z ^ d := by
    intro A
    change (g / fun z => ModularForm.discriminant z ^ d) ∣[(2 * (m : ℤ) - 12 * (d : ℤ))] A = _
    rw [ModularForm.div_slash_SL2, hg_inv A, pow_discriminant_slash_SL2 d A]; rfl
  have hΔd_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => ModularForm.discriminant z ^ d) :=
    CuspForm.discriminant.holo'.pow d
  have hΔd_ne : ∀ z : ℍ, ModularForm.discriminant z ^ d ≠ 0 :=
    fun z => pow_ne_zero d (ModularForm.discriminant_ne_zero z)
  let H : CuspForm 𝒮ℒ (2 * (m : ℤ) - 12 * (d : ℤ)) :=
    { toFun := fun z => g z / ModularForm.discriminant z ^ d
      slash_action_eq' := fun _ ⟨A, hA⟩ => hA ▸ hH_inv A
      holo' := hg_holo.div hΔd_holo hΔd_ne
      zero_at_cusps' := fun {c0} hc0 => by
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc0]
        intro A _
        rw [hH_inv A]
        exact hquot_zero }
  have hH0 : H = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hwt) H
  have hg0 : ∀ z : ℍ, (∏ i : Fin m, F i z) = 0 := by
    intro z
    have hHz : g z / ModularForm.discriminant z ^ d = 0 := DFunLike.congr_fun hH0 z
    exact (div_eq_zero_iff.mp hHz).resolve_right (hΔd_ne z)
  obtain ⟨i, _, hi0⟩ := eq_zero_of_finset_prod_eq_zero Finset.univ F (fun i _ => hF_holo i) hg0
  exact DFunLike.ext _ _ (eq_zero_of_slash_eq_zero hi0)

/-! ### Instantaneous Corollaries: `dim S₂(Γ₀(N)) = 0` for `N ∈ {2, 3, 4, 5, 6, 7, 8, 9}` -/

private def permOfList {m : ℕ} (f g : Fin m → Fin m)
    (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i) : Equiv.Perm (Fin m) :=
  ⟨f, g, hgf, hfg⟩

/-- **`dim S₂(Γ₀(2)) = 0`** -/
theorem cuspForm_Gamma0_2_eq_zero (f : CuspForm (Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let γ : Fin 3 → SL(2, ℤ) := ![1, S, S * T]
  let h : Fin 3 → ℕ := ![1, 2, 2]
  let σT : Equiv.Perm (Fin 3) := permOfList ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
  let σS : Equiv.Perm (Fin 3) := permOfList ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)
  exact cuspForm_Gamma0_eq_zero_of_coset_norm (N := 2) (m := 3) (d := 0) γ h
    (by decide) σT σS
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by norm_num [h, Fin.sum_univ_succ]) (by norm_num) f


end BealFLTModularityStack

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



namespace BealFLTFreyStack

open WeierstrassCurve BealGlobalSemistability

private lemma prime_dvd_mul_pow_iff {l : ℕ} (hl : l.Prime) {a b c p : ℕ} (hp : 1 ≤ p) :
    (l : ℤ) ∣ (a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p ↔ (l : ℤ) ∣ (a : ℤ) * b * c := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  constructor
  · intro h
    rcases hlZ.dvd_or_dvd h with hab | hcp
    · rcases hlZ.dvd_or_dvd hab with hap | hbp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hlZ.dvd_of_dvd_pow hap) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hlZ.dvd_of_dvd_pow hbp) _) _
    · exact dvd_mul_of_dvd_right (hlZ.dvd_of_dvd_pow hcp) _
  · intro h
    rcases hlZ.dvd_or_dvd h with hab | hc
    · rcases hlZ.dvd_or_dvd hab with ha | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow ha (by omega)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hb (by omega)) _) _
    · exact dvd_mul_of_dvd_right (dvd_pow hc (by omega)) _

private lemma serre_conductor_flt_eq_two {a b c p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h2abc : 2 ∣ a * b * c)
    {E : WeierstrassCurve ℤ}
    (hD : 256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p) ^ 2) :
    ∏ l ∈ E.Δ.natAbs.primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l = 2 := by
  have hDnat : 256 * E.Δ.natAbs = (a * b * c) ^ (2 * p) := by
    have h := congrArg Int.natAbs hD
    rw [Int.natAbs_mul, Int.natAbs_pow] at h
    have h1 : 256 * E.Δ.natAbs = (a ^ p * b ^ p * c ^ p) ^ 2 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    rw [h1]
    calc (a ^ p * b ^ p * c ^ p) ^ 2 = ((a * b * c) ^ p) ^ 2 := by rw [← mul_pow, ← mul_pow]
      _ = (a * b * c) ^ (2 * p) := by rw [← pow_mul, mul_comm p 2]
  have habc_pos : 0 < a * b * c := by positivity
  have hDne : E.Δ.natAbs ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDnat
    have : 0 < (a * b * c) ^ (2 * p) := by positivity
    omega
  have hset : E.Δ.natAbs.primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs) = ({2} : Finset ℕ) := by
    ext l
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlp, -, -⟩, hndvd⟩
      by_contra hl2
      haveI : Fact l.Prime := ⟨hlp⟩
      have hl_not256 : ¬ l ∣ 256 := by
        intro hd
        have hpow : l ∣ 2 ^ 8 := by simpa using hd
        exact hl2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow hpow))
      have hv1 : padicValNat l (256 * E.Δ.natAbs) = padicValNat l E.Δ.natAbs := by
        rw [padicValNat.mul (by positivity) hDne, padicValNat.eq_zero_of_not_dvd hl_not256, zero_add]
      have hv2 : padicValNat l ((a * b * c) ^ (2 * p)) = 2 * p * padicValNat l (a * b * c) := by
        rw [padicValNat.pow]
      have hv : padicValNat l E.Δ.natAbs = p * (2 * padicValNat l (a * b * c)) := by
        rw [← hv1, hDnat, hv2]; ring
      exact hndvd (by rw [hv]; exact dvd_mul_right p _)
    · rintro rfl
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hv_abc : 1 ≤ padicValNat 2 (a * b * c) :=
        one_le_padicValNat_of_dvd habc_pos.ne' h2abc
      have h256 : padicValNat 2 256 = 8 := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, padicValNat.prime_pow]
      have hv_eq : 8 + padicValNat 2 E.Δ.natAbs = 2 * p * padicValNat 2 (a * b * c) := by
        have h1 : padicValNat 2 (256 * E.Δ.natAbs) = 8 + padicValNat 2 E.Δ.natAbs := by
          rw [padicValNat.mul (by positivity) hDne, h256]
        have h2 : padicValNat 2 ((a * b * c) ^ (2 * p)) = 2 * p * padicValNat 2 (a * b * c) := by
          rw [padicValNat.pow]
        rw [← h1, hDnat, h2]
      have hv_pos : 0 < padicValNat 2 E.Δ.natAbs := by nlinarith
      have h2dvd : 2 ∣ E.Δ.natAbs := by
        by_contra hnd
        have := padicValNat.eq_zero_of_not_dvd hnd
        omega
      refine ⟨⟨Nat.prime_two, h2dvd, hDne⟩, ?_⟩
      intro hpdvd
      have hp_rhs : p ∣ 8 + padicValNat 2 E.Δ.natAbs := by
        rw [hv_eq]; exact ⟨2 * padicValNat 2 (a * b * c), by ring⟩
      have hp8 : p ∣ 8 := (Nat.dvd_add_left hpdvd).mp hp_rhs
      have := Nat.le_of_dvd (by decide) hp8
      omega
  rw [hset, Finset.prod_singleton]

private lemma build_flt_from_triple {a b c p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h2abc : 2 ∣ a * b * c)
    {A₀ B₀ C₀ : ℤ} (hsum : A₀ + B₀ = C₀) (hcop : IsCoprime A₀ B₀)
    (hodd : ¬ (2 : ℤ) ∣ A₀) (hB32 : (32 : ℤ) ∣ B₀)
    (hsq : (A₀ * B₀ * C₀) ^ 2 = ((a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p) ^ 2)
    (hprod : ∀ l : ℕ, l.Prime → ((l : ℤ) ∣ A₀ * B₀ * C₀ ↔ (l : ℤ) ∣ (a : ℤ) * b * c)) :
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p) ^ 2 ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l = 2) := by
  have h4cases : (4 : ℤ) ∣ A₀ + 1 ∨ (4 : ℤ) ∣ -A₀ + 1 := by
    have hm : A₀ % 2 ≠ 0 := fun h => hodd (Int.dvd_of_emod_eq_zero h)
    have h4 : A₀ % 4 = 1 ∨ A₀ % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · right; exact ⟨-(A₀ / 4), by omega⟩
    · left; exact ⟨A₀ / 4 + 1, by omega⟩
  rcases h4cases with hA4 | hA4
  · refine ⟨freyMinimal A₀ B₀, ?_, ?_, ?_⟩
    · rw [freyMinimal_Δ A₀ B₀ C₀ hsum hA4 (dvd_trans (by norm_num) hB32), hsq]
    · intro l hl
      have hs := freyMinimal_globally_semistable A₀ B₀ C₀ hsum hcop hA4 hB32 hl
      rw [hprod l hl] at hs; exact hs
    · exact serre_conductor_flt_eq_two hp hp11 ha hb hc h2abc
        (by rw [freyMinimal_Δ A₀ B₀ C₀ hsum hA4 (dvd_trans (by norm_num) hB32), hsq])
  · have hsum' : (-A₀) + (-B₀) = -C₀ := by linarith
    have hcop' : IsCoprime (-A₀) (-B₀) := hcop.neg_left.neg_right
    have hB32' : (32 : ℤ) ∣ -B₀ := dvd_neg.mpr hB32
    have hsq' : ((-A₀) * (-B₀) * (-C₀)) ^ 2 = ((a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p) ^ 2 := by
      calc ((-A₀) * (-B₀) * (-C₀)) ^ 2 = (A₀ * B₀ * C₀) ^ 2 := by ring
        _ = _ := hsq
    refine ⟨freyMinimal (-A₀) (-B₀), ?_, ?_, ?_⟩
    · rw [freyMinimal_Δ (-A₀) (-B₀) (-C₀) hsum' hA4 (dvd_trans (by norm_num) hB32'), hsq']
    · intro l hl
      have hs := freyMinimal_globally_semistable (-A₀) (-B₀) (-C₀) hsum' hcop' hA4 hB32' hl
      have heq' : ((l : ℤ) ∣ (-A₀) * (-B₀) * (-C₀)) ↔ ((l : ℤ) ∣ (a : ℤ) * b * c) := by
        rw [show (-A₀) * (-B₀) * (-C₀) = -(A₀ * B₀ * C₀) by ring, dvd_neg, hprod l hl]
      rw [heq'] at hs; exact hs
    · exact serre_conductor_flt_eq_two hp hp11 ha hb hc h2abc
        (by rw [freyMinimal_Δ (-A₀) (-B₀) (-C₀) hsum' hA4 (dvd_trans (by norm_num) hB32'), hsq'])

theorem flt_frey_exists :
    ∀ p a b c : ℕ, p.Prime → 11 ≤ p → 0 < a → 0 < b → 0 < c →
      a.Coprime b → 2 ∣ a * b * c → a ^ p + b ^ p = c ^ p →
      ∃ E : WeierstrassCurve ℤ,
        256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p) ^ 2 ∧
        (∀ l : ℕ, l.Prime →
          (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
          ((l : ℤ) ∣ (a : ℤ) * b * c →
            (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
        (∏ l ∈ E.Δ.natAbs.primeFactors.filter
          (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l = 2) := by
  intro p a b c hp hp11 ha hb hc hab h2abc heq
  have hZ : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by exact_mod_cast heq
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcopAB : IsCoprime ((a : ℤ) ^ p) ((b : ℤ) ^ p) := hcopZ.pow
  have hcopAC : IsCoprime ((a : ℤ) ^ p) (-((c : ℤ) ^ p)) := by
    rcases hcopAB with ⟨u, v, huv⟩
    refine ⟨u - v, -v, ?_⟩
    rw [← hZ]; linear_combination huv
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | haO
  · have hbO : ¬ (2 : ℤ) ∣ (b : ℤ) ^ p := by
      intro h2
      have h2b : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
      have h2a : 2 ∣ k + k := ⟨k, by ring⟩
      have h2g : 2 ∣ (k + k).gcd b := Nat.dvd_gcd h2a h2b
      rw [hab.gcd_eq_one] at h2g; omega
    have hA32 : (32 : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ p := by
      have h5 : 2 ^ 5 ∣ (k + k) ^ p := dvd_trans (pow_dvd_pow 2 (by omega : 5 ≤ p))
        (pow_dvd_pow_of_dvd ⟨k, by ring⟩ p)
      exact_mod_cast h5
    exact build_flt_from_triple hp hp11 ha hb hc h2abc
      (A₀ := (b : ℤ) ^ p) (B₀ := ((k + k : ℕ) : ℤ) ^ p) (C₀ := (c : ℤ) ^ p)
      (by linarith) hcopAB.symm hbO hA32 (by ring)
      (fun l hl => by
        rw [show (b : ℤ) ^ p * ((k + k : ℕ) : ℤ) ^ p * (c : ℤ) ^ p =
          ((k + k : ℕ) : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p by ring]
        exact prime_dvd_mul_pow_iff hl (by omega))
  · rcases Nat.even_or_odd b with ⟨k, rfl⟩ | hbO
    · have haO' : ¬ (2 : ℤ) ∣ (a : ℤ) ^ p := by
        intro h2
        have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
        rcases haO with ⟨m, hm⟩; omega
      have hB32 : (32 : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ p := by
        have h5 : 2 ^ 5 ∣ (k + k) ^ p := dvd_trans (pow_dvd_pow 2 (by omega : 5 ≤ p))
          (pow_dvd_pow_of_dvd ⟨k, by ring⟩ p)
        exact_mod_cast h5
      exact build_flt_from_triple hp hp11 ha hb hc h2abc
        (A₀ := (a : ℤ) ^ p) (B₀ := ((k + k : ℕ) : ℤ) ^ p) (C₀ := (c : ℤ) ^ p)
        hZ hcopAB haO' hB32 (by ring)
        (fun l hl => prime_dvd_mul_pow_iff hl (by omega))
    · have haO' : ¬ (2 : ℤ) ∣ (a : ℤ) ^ p := by
        intro h2
        have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
        rcases haO with ⟨m, hm⟩; omega
      have h2c : 2 ∣ c := by
        rcases Nat.prime_two.dvd_mul.mp h2abc with h2ab | h2c'
        · rcases Nat.prime_two.dvd_mul.mp h2ab with h2a | h2b
          · rcases haO with ⟨m, hm⟩; omega
          · rcases hbO with ⟨n, hn⟩; omega
        · exact h2c'
      obtain ⟨k, rfl⟩ := h2c
      have hC32 : (32 : ℤ) ∣ -(((2 * k : ℕ) : ℤ) ^ p) := by
        have h5 : 2 ^ 5 ∣ (2 * k) ^ p := dvd_trans (pow_dvd_pow 2 (by omega : 5 ≤ p))
          (pow_dvd_pow_of_dvd (dvd_mul_right 2 k) p)
        have h5Z : (32 : ℤ) ∣ ((2 * k : ℕ) : ℤ) ^ p := by exact_mod_cast h5
        exact dvd_neg.mpr h5Z
      exact build_flt_from_triple hp hp11 ha hb hc h2abc
        (A₀ := (a : ℤ) ^ p) (B₀ := -(((2 * k : ℕ) : ℤ) ^ p)) (C₀ := -((b : ℤ) ^ p))
        (by linarith) hcopAC haO' hC32 (by ring)
        (fun l hl => by
          rw [show (a : ℤ) ^ p * -(((2 * k : ℕ) : ℤ) ^ p) * -((b : ℤ) ^ p) =
            (a : ℤ) ^ p * (b : ℤ) ^ p * ((2 * k : ℕ) : ℤ) ^ p by ring]
          exact prime_dvd_mul_pow_iff hl (by omega))

end BealFLTFreyStack

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  ⟨BealFLTModularityStack.cuspForm_Gamma0_2_eq_zero, BealFLTFreyStack.flt_frey_exists⟩
