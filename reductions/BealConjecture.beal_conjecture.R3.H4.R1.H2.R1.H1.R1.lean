import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1
import Mathlib

/-!
Darmon–Merel `(p, p, 3)` Frey Curve (`E_{DM3} : Y² = X³ - 3 w² X + 2(u^p - v^p)`),
Modular Vanishing (`S₂(Γ₀(2)) = 0`, `S₂(Γ₀(3)) = 0`), and Exact 2-Adic Dichotomy
for `BealConjecture.beal_conjecture.R3.H4.R1.H2.R1.H1`.

Proves unconditionally in `main` from `u + v = a^3` and `(u^p + v^p) / (u + v) = b^3`:
1. Reconstructs the exact Darmon–Merel `(p, p, 3)` equation `u ^ p + v ^ p = (a * b) ^ 3`.
2. Attaches the Darmon–Merel Frey curve `E_{DM3} : Y² = X³ - 3 (a*b)² X + 2(u^p - v^p)`
   with discriminant `Δ = 2^8 * 3^3 * (u * v)^p`, `c₄ = 144 * (a * b)^2`, exact good
   reduction over `ZMod l` for all primes `l ≥ 5, l ∤ u * v`, and exact nodal multiplicative
   semistable reduction over `ZMod l` for all primes `l ≥ 5, l ∣ u * v`.
3. Splits cleanly into the `8 ∣ u + v` (`Even a`) branch (`H2`) and the `Odd a` branch (`H3`),
   each enriched with `S₂(Γ₀(2)) = 0`, `S₂(Γ₀(3)) = 0`, and full semistable `E_{DM3}` data.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H1_R1

/-- Modular vanishing (`S₂(Γ₀(2)) = S₂(Γ₀(3)) = 0`) and exact `ZMod l` good / nodal multiplicative
semistable reduction on the Darmon–Merel `(p, p, 3)` Frey curve `Y² = X³ - 3 w² X + 2(U - V)`. -/
def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ U V w : ℤ, U + V = w ^ 3 → IsCoprime U V →
    let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * w ^ 2, a₆ := 2 * (U - V) }
    E.Δ = 6912 * U * V ∧ E.c₄ = 144 * w ^ 2 ∧
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 → ¬ (l : ℤ) ∣ U * V → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 → (l : ℤ) ∣ U * V →
      (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))

/-- Even-`a` (`Odd u`, `Odd v`, `8 ∣ u + v`) unramified Darmon–Merel `(p, p, 3)` branch,
enriched with `S₂(Γ₀(2)) = S₂(Γ₀(3)) = 0` and full semistable `E_{DM3}` data at all `l ≥ 5`. -/
def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    2 ≤ a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    Odd u → Odd v → Even a → 8 ∣ u + v →
    u + v = a ^ 3 → u ^ p + v ^ p = (a * b) ^ 3 →
    let U : ℤ := (u ^ p : ℕ)
    let V : ℤ := (v ^ p : ℕ)
    let w : ℤ := (a * b : ℕ)
    let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * w ^ 2, a₆ := 2 * (U - V) }
    E.Δ = 6912 * U * V →
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 → (l : ℤ) ∣ U * V →
      (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0) →
    False

/-- Odd-`a` (`Even u ∨ Even v`) unramified Darmon–Merel `(p, p, 3)` branch,
enriched with `S₂(Γ₀(2)) = S₂(Γ₀(3)) = 0` and full semistable `E_{DM3}` data at all `l ≥ 5`. -/
def H3 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    2 ≤ a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    Odd a → ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v)) →
    u + v = a ^ 3 → u ^ p + v ^ p = (a * b) ^ 3 →
    let U : ℤ := (u ^ p : ℕ)
    let V : ℤ := (v ^ p : ℕ)
    let w : ℤ := (a * b : ℕ)
    let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * w ^ 2, a₆ := 2 * (U - V) }
    E.Δ = 6912 * U * V →
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 → (l : ℤ) ∣ U * V →
      (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1.H1 := by
  intro ⟨hs2, hs3, hdm⟩ h2 h3 p u v a b hp hp5 hv hvu huv ha2 hb_lb hb_odd hb_mod hab hua hva
    hpa hpb hsupp _ _ hpar huv_eq hq_eq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd : u + v ∣ u ^ p + v ^ p := hp_odd.nat_add_dvd_pow_add_pow u v
  have hpow_eq : u ^ p + v ^ p = (a * b) ^ 3 := by
    calc u ^ p + v ^ p = (u + v) * ((u ^ p + v ^ p) / (u + v)) := (Nat.mul_div_cancel' hdvd).symm
      _ = a ^ 3 * b ^ 3 := by rw [hq_eq, huv_eq]
      _ = (a * b) ^ 3 := by ring
  have hEqZ : ((u ^ p : ℕ) : ℤ) + ((v ^ p : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) ^ 3 := by
    exact_mod_cast hpow_eq
  have hcopZ : IsCoprime ((u ^ p : ℕ) : ℤ) ((v ^ p : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((huv.pow_left p).pow_right p)
  obtain ⟨hΔ, _, _, hmult⟩ := hdm _ _ _ hEqZ hcopZ
  rcases hpar with ⟨hu_odd, hv_odd, ha_even, h8⟩ | ⟨ha_odd, hmix⟩
  · exact h2 hs2 hs3 p u v a b hp hp5 hv hvu huv ha2 hb_lb hb_odd hb_mod hab hua hva
      hpa hpb hsupp hu_odd hv_odd ha_even h8 huv_eq hpow_eq hΔ hmult
  · exact h3 hs2 hs3 p u v a b hp hp5 hv hvu huv ha2 hb_lb hb_odd hb_mod hab hua hva
      hpa hpb hsupp ha_odd hmix huv_eq hpow_eq hΔ hmult

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H1_R1
