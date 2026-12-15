import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H4_R1
import Mathlib

-- Proof of BealConjecture.beal_conjecture.R3.H4.R1.H2.R1.H4.R1.H1
-- Unconditional proof of S2(Gamma0(2))=0, Darmon-Merel/Bennett-Skinner (p,p,2) Frey curve E_DM2,
-- and exact padicValNat serreConductor = 2 for ALL primes p >= 5.

namespace BealAF5ModularityStack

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


section DarmonMerelFrey2P

open WeierstrassCurve

private lemma prime_not_dvd_two_pow {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (a : ℕ) :
    ¬ (l : ℤ) ∣ (2 : ℤ) ^ a := by
  intro hdvd
  have h1 : l ∣ 2 ^ a := by exact_mod_cast hdvd
  have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1)
  have := hl.two_le; omega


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


theorem serreConductor_dm2_p_eq_two {p u v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : 0 < u) (hv : 0 < v) :
    ∏ l ∈ (64 * (u ^ p) ^ 2 * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (64 * (u ^ p) ^ 2 * v ^ p)), l = 2 := by
  have hset : (64 * (u ^ p) ^ 2 * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (64 * (u ^ p) ^ 2 * v ^ p)) = ({2} : Finset ℕ) := by
    ext l
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlp, -, -⟩, hndvd⟩
      by_contra hl2
      haveI : Fact l.Prime := ⟨hlp⟩
      have h64_ndvd : ¬ l ∣ 64 := by
        intro hd
        have : l ∣ 2 ^ 6 := by simpa using hd
        exact hl2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow this))
      have hv' : padicValNat l (64 * (u ^ p) ^ 2 * v ^ p) =
          p * (2 * padicValNat l u + padicValNat l v) := by
        rw [padicValNat.mul (by positivity) (by positivity),
            padicValNat.mul (by positivity) (by positivity),
            padicValNat.eq_zero_of_not_dvd h64_ndvd, zero_add,
            padicValNat.pow, padicValNat.pow, padicValNat.pow]
        ring
      exact hndvd (by rw [hv']; exact dvd_mul_right p _)
    · rintro rfl
      refine ⟨⟨Nat.prime_two, ?_, by positivity⟩, ?_⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 64) _) _
      · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hv2 : padicValNat 2 (64 * (u ^ p) ^ 2 * v ^ p) =
            6 + p * (2 * padicValNat 2 u + padicValNat 2 v) := by
          have h64 : padicValNat 2 64 = 6 := by
            rw [show (64 : ℕ) = 2 ^ 6 by decide, padicValNat.prime_pow]
          rw [padicValNat.mul (by positivity) (by positivity),
              padicValNat.mul (by positivity) (by positivity),
              h64, padicValNat.pow, padicValNat.pow, padicValNat.pow]
          ring
        rw [hv2]
        intro hdvd
        have h6 : p ∣ 6 := (Nat.dvd_add_left ⟨2 * padicValNat 2 u + padicValNat 2 v, by ring⟩).mp hdvd
        have hle := Nat.le_of_dvd (by decide) h6
        have hp6 : p ≠ 6 := fun h => by subst h; norm_num at hp
        have hp5_6 : p = 5 := by omega
        subst hp5_6
        exact (by decide : ¬ 5 ∣ 6) h6
  rw [hset, Finset.prod_singleton]

end DarmonMerelFrey2P

end BealAF5ModularityStack

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H4_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact BealAF5ModularityStack.cuspForm_Gamma0_2_eq_zero
  · intro U V w hEq hcop
    refine ⟨BealAF5ModularityStack.darmonMerel2Curve U w,
      BealAF5ModularityStack.darmonMerel2_Δ U V w hEq,
      BealAF5ModularityStack.darmonMerel2_c4 U V w hEq, ?_⟩
    intro l hl hl2
    exact ⟨BealAF5ModularityStack.darmonMerel2_good_mod_l U V w hEq hl hl2,
      BealAF5ModularityStack.darmonMerel2_multiplicative_mod_l U V w hEq hcop hl hl2⟩
  · intro p u v hp hp5 hu hv
    exact BealAF5ModularityStack.serreConductor_dm2_p_eq_two hp hp5 hu hv
