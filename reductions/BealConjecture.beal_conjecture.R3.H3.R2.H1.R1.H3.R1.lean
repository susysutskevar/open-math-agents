import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# First-Case FLT (`p ≥ 197`): Frey-Hellegouarch 2-Torsion, Exact `ZMod l` Semistable Reduction, and `dim S₂(Γ₀(2)) = 0`

Reduces `BealConjecture.beal_conjecture.R3.H3.R2.H1.R1.H3` (First-Case FLT for `p ≥ 197`) into two
explicit pillars:
* `H1`: Unconditional arithmetic & modular-forms foundation (proved completely in the accompanying
  `H1.lean` proof with zero `sorry`):
  1. `dim S₂(Γ₀(2)) = 0`: every `f : CuspForm (Gamma0 2) 2` is identically `0`.
  2. For every coprime triple `A + B = C` (`A * B * C ≠ 0`), the Frey-Hellegouarch curve
     `E : Y² = X (X - A) (X + B)` over `ℤ` satisfies `E.Δ = 16 * (A * B * C)²`, has full rational
     2-torsion `E[2](ℚ) ≅ (ℤ/2ℤ)²`, has good reduction `(E.baseChange (ZMod l)).Δ ≠ 0` at every odd
     prime `l ∤ A * B * C`, and has nodal multiplicative reduction
     `(E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0` at every odd prime `l ∣ A * B * C`.
* `H2`: Wiles-Ribet modularity & level-lowering contradiction: given `S₂(Γ₀(2)) = 0` and the
  Frey-Hellegouarch curve `E` with all proven arithmetic properties above for `A = a^p, B = b^p, C = c^p`,
  derive `False`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H3_R1

/-- Unconditional foundation: `S₂(Γ₀(2)) = 0` plus full rational 2-torsion `E[2](ℚ) ≅ (ℤ/2ℤ)²`
and exact good / multiplicative reduction over `ZMod l` for every Frey-Hellegouarch curve. -/
def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ A B C : ℤ, A + B = C → A ≠ 0 → B ≠ 0 → C ≠ 0 → IsCoprime A B →
    ∃ E : WeierstrassCurve ℤ,
      E.Δ = 16 * (A * B * C) ^ 2 ∧
      E.c₄ = 16 * (A ^ 2 + A * B + B ^ 2) ∧
      (∃ P₀ PA PB : ((E.baseChange ℚ).toAffine).Point,
        P₀ ≠ 0 ∧ PA ≠ 0 ∧ PB ≠ 0 ∧ P₀ ≠ PA ∧ P₀ ≠ PB ∧ PA ≠ PB ∧
        P₀ + P₀ = 0 ∧ PA + PA = 0 ∧ PB + PB = 0 ∧ P₀ + PA = PB) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → ¬ (l : ℤ) ∣ A * B * C → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → (l : ℤ) ∣ A * B * C →
        (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))

/-- Wiles-Ribet modularity & level-lowering wall for First-Case FLT (`p ≥ 197`), given
`S₂(Γ₀(2)) = 0` and the Frey-Hellegouarch curve `E` with full `E[2](ℚ)` and `ZMod l` reduction. -/
def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p a b c : ℕ, p.Prime → 197 ≤ p → 0 < b → b < a → a.Coprime b →
    ¬ p ∣ a → ¬ p ∣ b → ¬ p ∣ c → a ^ p + b ^ p = c ^ p →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = 16 * (((a : ℤ) ^ p) * ((b : ℤ) ^ p) * ((c : ℤ) ^ p)) ^ 2 →
      E.c₄ = 16 * (((a : ℤ) ^ p) ^ 2 + ((a : ℤ) ^ p) * ((b : ℤ) ^ p) + ((b : ℤ) ^ p) ^ 2) →
      (∃ P₀ PA PB : ((E.baseChange ℚ).toAffine).Point,
        P₀ ≠ 0 ∧ PA ≠ 0 ∧ PB ≠ 0 ∧ P₀ ≠ PA ∧ P₀ ≠ PB ∧ PA ≠ PB ∧
        P₀ + P₀ = 0 ∧ PA + PA = 0 ∧ PB + PB = 0 ∧ P₀ + PA = PB) →
      (∀ l : ℕ, l.Prime → l ≠ 2 → ¬ (l : ℤ) ∣ (a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p →
        (E.baseChange (ZMod l)).Δ ≠ 0) →
      (∀ l : ℕ, l.Prime → l ≠ 2 → (l : ℤ) ∣ (a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p →
        (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0) →
      False

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1.H3 := by
  intro ⟨hS2, hFrey⟩ hMod p a b c s t hp hp197 hb hba hab hpa hpb hpc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hc hdiv
  have ha0 : 0 < a := lt_trans hb hba
  have hab_pos : 0 < a + b := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd_sum : a + b ∣ a ^ p + b ^ p := hp_odd.nat_add_dvd_pow_add_pow a b
  have hmul : (a + b) * ((a ^ p + b ^ p) / (a + b)) = a ^ p + b ^ p := Nat.mul_div_cancel' hdvd_sum
  have heq : a ^ p + b ^ p = c ^ p := by
    rw [← hmul, hdiv, hs, hc, mul_pow]
  have hc0 : 0 < c := by
    by_contra h0; push Not at h0
    have hc_eq0 : c = 0 := by omega
    rw [hc_eq0, zero_pow hp.ne_zero] at heq
    have : 0 < a ^ p := pow_pos ha0 p
    omega
  have hABC : ((a : ℤ) ^ p) + ((b : ℤ) ^ p) = ((c : ℤ) ^ p) := by exact_mod_cast heq
  have hA0 : ((a : ℤ) ^ p) ≠ 0 := pow_ne_zero p (Int.natCast_ne_zero.mpr ha0.ne')
  have hB0 : ((b : ℤ) ^ p) ≠ 0 := pow_ne_zero p (Int.natCast_ne_zero.mpr hb.ne')
  have hC0 : ((c : ℤ) ^ p) ≠ 0 := pow_ne_zero p (Int.natCast_ne_zero.mpr hc0.ne')
  have hcopZ : IsCoprime ((a : ℤ) ^ p) ((b : ℤ) ^ p) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hab)).pow_left.pow_right
  obtain ⟨E, hΔ, hc4, htor, hgood, hmult⟩ := hFrey _ _ _ hABC hA0 hB0 hC0 hcopZ
  exact hMod hS2 p a b c hp hp197 hb hba hab hpa hpb hpc heq E hΔ hc4 htor hgood hmult

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H3_R1
