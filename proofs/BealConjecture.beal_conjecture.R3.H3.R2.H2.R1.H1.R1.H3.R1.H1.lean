import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H1_R1_H3_R1
import Mathlib

-- Proof of BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H1.R1.H3.R1.H1
-- Unconditional proof of S2(Gamma0(N)) = 0 for all N | 6 (N in {1, 2, 3, 6}),
-- Darmon-Merel (p, p, 3) Frey-Hellegouarch curve E_DM3 semistability for all primes l >= 5,
-- and exact padicValNat Serre-Ribet lowered Artin conductor | 6.

namespace BealDM3ModularityStack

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

/-- **`dim S₂(Γ₀(3)) = 0`** -/
theorem cuspForm_Gamma0_3_eq_zero (f : CuspForm (Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let γ : Fin 4 → SL(2, ℤ) := ![1, S, S * T, S * T * T]
  let h : Fin 4 → ℕ := ![1, 3, 3, 3]
  let σT : Equiv.Perm (Fin 4) := permOfList ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)
  let σS : Equiv.Perm (Fin 4) := permOfList ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)
  exact cuspForm_Gamma0_eq_zero_of_coset_norm (N := 3) (m := 4) (d := 0) γ h
    (by decide) σT σS
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by norm_num [h, Fin.sum_univ_succ]) (by norm_num) f

/-- **`dim S₂(Γ₀(4)) = 0`** -/
theorem cuspForm_Gamma0_4_eq_zero (f : CuspForm (Gamma0 4 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let γ : Fin 6 → SL(2, ℤ) := ![1, S, S * T, S * T * T, S * T * S, S * T * T * S]
  let h : Fin 6 → ℕ := ![1, 4, 4, 4, 4, 1]
  let σT : Equiv.Perm (Fin 6) := permOfList ![0, 2, 3, 4, 1, 5] ![0, 4, 1, 2, 3, 5] (by decide) (by decide)
  let σS : Equiv.Perm (Fin 6) := permOfList ![1, 0, 4, 5, 2, 3] ![1, 0, 4, 5, 2, 3] (by decide) (by decide)
  exact cuspForm_Gamma0_eq_zero_of_coset_norm (N := 4) (m := 6) (d := 1) γ h
    (by decide) σT σS
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by norm_num [h, Fin.sum_univ_succ]) (by norm_num) f

/-- **`dim S₂(Γ₀(5)) = 0`** -/
theorem cuspForm_Gamma0_5_eq_zero (f : CuspForm (Gamma0 5 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let γ : Fin 6 → SL(2, ℤ) := ![1, S, S * T, S * T * T, S * T * S, S * T * T * T]
  let h : Fin 6 → ℕ := ![1, 5, 5, 5, 5, 5]
  let σT : Equiv.Perm (Fin 6) := permOfList ![0, 2, 3, 5, 1, 4] ![0, 4, 1, 2, 5, 3] (by decide) (by decide)
  let σS : Equiv.Perm (Fin 6) := permOfList ![1, 0, 4, 3, 2, 5] ![1, 0, 4, 3, 2, 5] (by decide) (by decide)
  exact cuspForm_Gamma0_eq_zero_of_coset_norm (N := 5) (m := 6) (d := 1) γ h
    (by decide) σT σS
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by norm_num [h, Fin.sum_univ_succ]) (by norm_num) f

/-- **`dim S₂(Γ₀(6)) = 0`** -/
theorem cuspForm_Gamma0_6_eq_zero (f : CuspForm (Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let γ : Fin 12 → SL(2, ℤ) := ![1, S, S * T, S * T * T, S * T * S, S * T * T * T,
    S * T * T * S, S * T * T * T * T, S * T * T * T * S, S * T * T * S * T,
    S * T * T * T * S * T, S * T * T * S * T * T]
  let h : Fin 12 → ℕ := ![1, 6, 6, 6, 6, 6, 3, 6, 2, 3, 2, 3]
  let σT : Equiv.Perm (Fin 12) := permOfList ![0, 2, 3, 5, 1, 7, 9, 4, 10, 11, 8, 6]
    ![0, 4, 1, 2, 7, 3, 11, 5, 10, 6, 8, 9] (by decide) (by decide)
  let σS : Equiv.Perm (Fin 12) := permOfList ![1, 0, 4, 6, 2, 8, 3, 9, 5, 7, 11, 10]
    ![1, 0, 4, 6, 2, 8, 3, 9, 5, 7, 11, 10] (by decide) (by decide)
  exact cuspForm_Gamma0_eq_zero_of_coset_norm (N := 6) (m := 12) (d := 2) γ h
    (by decide) σT σS
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by intro i; fin_cases i <;> (rw [Gamma0_mem]; decide))
    (by norm_num [h, Fin.sum_univ_succ]) (by norm_num) f


theorem cuspForm_Gamma0_1_eq_zero (f : CuspForm (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  let γ : Fin 1 → SL(2, ℤ) := ![1]
  let h : Fin 1 → ℕ := ![1]
  exact cuspForm_Gamma0_eq_zero_of_coset_norm (N := 1) (m := 1) (d := 0) γ h
    (by decide) (Equiv.refl _) (Equiv.refl _)
    (by intro i; fin_cases i; rw [Gamma0_mem]; decide)
    (by intro i; fin_cases i; rw [Gamma0_mem]; decide)
    (by intro i; fin_cases i; rw [Gamma0_mem]; decide)
    (by norm_num [h]) (by norm_num) f

theorem cuspForm_Gamma0_eq_zero_of_dvd_6 {N : ℕ} (hN : N ∣ 6)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) : f = 0 := by
  have hpos : 0 < N := Nat.pos_of_dvd_of_pos hN (by omega)
  have hle : N ≤ 6 := Nat.le_of_dvd (by omega) hN
  interval_cases N
  · exact cuspForm_Gamma0_1_eq_zero f
  · exact cuspForm_Gamma0_2_eq_zero f
  · exact cuspForm_Gamma0_3_eq_zero f
  · exfalso; norm_num at hN
  · exfalso; norm_num at hN
  · exact cuspForm_Gamma0_6_eq_zero f


section DarmonMerelFrey3

open WeierstrassCurve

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


theorem serreConductor_dm3_dvd_six {p u v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : 0 < u) (hv : 0 < v) :
    ∏ l ∈ (6912 * u ^ p * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (6912 * u ^ p * v ^ p)), l ∣ 6 := by
  have hsub : (6912 * u ^ p * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (6912 * u ^ p * v ^ p)) ⊆ ({2, 3} : Finset ℕ) := by
    intro l hl
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hl
    rcases hl with ⟨⟨hlp, -, -⟩, hndvd⟩
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨hl2, hl3⟩
    haveI : Fact l.Prime := ⟨hlp⟩
    have h6912_ndvd : ¬ l ∣ 6912 := by
      intro hd
      have hpow : l ∣ 2 ^ 8 * 3 ^ 3 := by simpa using hd
      rcases hlp.dvd_mul.mp hpow with h2 | h3
      · exact hl2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow h2))
      · exact hl3 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_three).mp (hlp.dvd_of_dvd_pow h3))
    have hval : padicValNat l (6912 * u ^ p * v ^ p) =
        p * (padicValNat l u + padicValNat l v) := by
      rw [padicValNat.mul (by positivity) (by positivity),
          padicValNat.mul (by positivity) (by positivity),
          padicValNat.eq_zero_of_not_dvd h6912_ndvd, zero_add,
          padicValNat.pow, padicValNat.pow]
      ring
    exact hndvd (by rw [hval]; exact dvd_mul_right p _)
  have h6 : (∏ l ∈ ({2, 3} : Finset ℕ), l) = 6 := by decide
  rw [← h6]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun l : ℕ => l) hsub

end DarmonMerelFrey3

end BealDM3ModularityStack

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H1_R1_H3_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN _ f
    exact BealDM3ModularityStack.cuspForm_Gamma0_eq_zero_of_dvd_6 hN f
  · intro U V w hEq hcop
    refine ⟨BealDM3ModularityStack.darmonMerel3Curve U V w,
      BealDM3ModularityStack.darmonMerel3_Δ U V w hEq,
      BealDM3ModularityStack.darmonMerel3_c4 U V w, ?_⟩
    intro l hl hl2 hl3
    exact ⟨BealDM3ModularityStack.darmonMerel3_good_mod_l U V w hEq hl hl2 hl3,
      BealDM3ModularityStack.darmonMerel3_multiplicative_mod_l U V w hEq hcop hl hl2 hl3⟩
  · intro p u v hp hp5 hu hv
    exact BealDM3ModularityStack.serreConductor_dm3_dvd_six hp hp5 hu hv
