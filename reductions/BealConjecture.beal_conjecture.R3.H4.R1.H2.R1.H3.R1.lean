import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1
import Mathlib

/-!
Darmon–Merel `(p, p, 4)` Frey Curve (`E_{DM2} : Y² = X³ - 2 (a*b)² X² + u^p X`),
Modular Vanishing (`S₂(Γ₀(2)) = 0`, `S₂(Γ₀(3)) = 0`), Rational 2-Torsion, and Mod-16 Trichotomy
for `BealConjecture.beal_conjecture.R3.H4.R1.H2.R1.H3`.

Proves unconditionally in `main` from `u + v = a^4` and `(u^p + v^p) / (u + v) = b^4`:
1. Reconstructs the exact Darmon–Merel `(p, p, 4)` equation `u ^ p + v ^ p = ((a * b) ^ 2) ^ 2`.
2. Attaches the Darmon–Merel Frey curve `E_{DM2} : Y² = X³ - 2 (a*b)² X² + u^p X`
   with discriminant `Δ = 2^6 * (u^2 * v)^p`, `c₄ = 16 * (u^p + 4 * v^p)`, explicit rational
   2-torsion point `P₀ = (0, 0)`, exact good reduction over `ZMod l` for every odd prime `l ∤ u * v`,
   and exact nodal multiplicative semistable reduction over `ZMod l` for every odd prime `l ∣ u * v`.
3. Splits cleanly into the `16 ∣ u + v` (`Even a`) branch (`H2`) and the `Odd a` (`16 ∣ u ∨ 16 ∣ v`)
   branch (`H3`), each enriched with `S₂(Γ₀(2)) = 0`, `S₂(Γ₀(3)) = 0`, and full semistable `E_{DM2}` data.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H3_R1

/-- Modular vanishing (`S₂(Γ₀(2)) = S₂(Γ₀(3)) = 0`), rational 2-torsion, and exact `ZMod l`
good / nodal multiplicative semistable reduction on the Darmon–Merel `(p, p, 4)` Frey curve
`Y² = X³ - 2 w X² + U X`. -/
def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ U V w : ℤ, U + V = w ^ 2 → U ≠ 0 → V ≠ 0 → IsCoprime U V →
    let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := -2 * w, a₃ := 0, a₄ := U, a₆ := 0 }
    E.Δ = 64 * U ^ 2 * V ∧ E.c₄ = 16 * (U + 4 * V) ∧
    (∃ P₀ : (E.baseChange ℚ).toAffine.Point, P₀ ≠ 0 ∧ P₀ + P₀ = 0) ∧
    (∀ l : ℕ, l.Prime → l ≠ 2 → ¬ (l : ℤ) ∣ U * V → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
    (∀ l : ℕ, l.Prime → l ≠ 2 → (l : ℤ) ∣ U * V →
      (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))

/-- Even-`a` (`Odd u`, `Odd v`, `16 ∣ u + v`) unramified Darmon–Merel `(p, p, 4)` branch,
enriched with `S₂(Γ₀(2)) = S₂(Γ₀(3)) = 0`, rational 2-torsion, and semistable `E_{DM2}` at all odd `l`. -/
def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    2 ≤ a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    Odd u → Odd v → Even a → 16 ∣ u + v →
    u + v = a ^ 4 → u ^ p + v ^ p = (a * b) ^ 4 →
    let U : ℤ := (u ^ p : ℕ)
    let V : ℤ := (v ^ p : ℕ)
    let w : ℤ := ((a * b) ^ 2 : ℕ)
    let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := -2 * w, a₃ := 0, a₄ := U, a₆ := 0 }
    E.Δ = 64 * U ^ 2 * V →
    (∃ P₀ : (E.baseChange ℚ).toAffine.Point, P₀ ≠ 0 ∧ P₀ + P₀ = 0) →
    (∀ l : ℕ, l.Prime → l ≠ 2 → (l : ℤ) ∣ U * V →
      (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0) →
    False

/-- Odd-`a` (`16 ∣ u ∧ v % 16 = 1` or `16 ∣ v ∧ u % 16 = 1`) unramified Darmon–Merel `(p, p, 4)`
branch, enriched with `S₂(Γ₀(2)) = S₂(Γ₀(3)) = 0`, rational 2-torsion, and semistable `E_{DM2}`. -/
def H3 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 3 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    2 ≤ a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    Odd a → ((Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨ (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 → u ^ p + v ^ p = (a * b) ^ 4 →
    let U : ℤ := (u ^ p : ℕ)
    let V : ℤ := (v ^ p : ℕ)
    let w : ℤ := ((a * b) ^ 2 : ℕ)
    let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := -2 * w, a₃ := 0, a₄ := U, a₆ := 0 }
    E.Δ = 64 * U ^ 2 * V →
    (∃ P₀ : (E.baseChange ℚ).toAffine.Point, P₀ ≠ 0 ∧ P₀ + P₀ = 0) →
    (∀ l : ℕ, l.Prime → l ≠ 2 → (l : ℤ) ∣ U * V →
      (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1.H3 := by
  intro ⟨hs2, hs3, hdm⟩ h2 h3 p u v a b hp hp5 hv hvu huv ha2 hb_lb hb_odd hb_mod hab hua hva
    hpa hpb hsupp _ _ hpar huv_eq hq_eq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd : u + v ∣ u ^ p + v ^ p := hp_odd.nat_add_dvd_pow_add_pow u v
  have hpow_eq : u ^ p + v ^ p = (a * b) ^ 4 := by
    calc u ^ p + v ^ p = (u + v) * ((u ^ p + v ^ p) / (u + v)) := (Nat.mul_div_cancel' hdvd).symm
      _ = a ^ 4 * b ^ 4 := by rw [hq_eq, huv_eq]
      _ = (a * b) ^ 4 := by ring
  have hEqZ : ((u ^ p : ℕ) : ℤ) + ((v ^ p : ℕ) : ℤ) = (((a * b) ^ 2 : ℕ) : ℤ) ^ 2 := by
    have h4 : u ^ p + v ^ p = ((a * b) ^ 2) ^ 2 := by rw [hpow_eq]; ring
    exact_mod_cast h4
  have hUZ : ((u ^ p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos (by omega : 0 < u)).ne'
  have hVZ : ((v ^ p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hv).ne'
  have hcopZ : IsCoprime ((u ^ p : ℕ) : ℤ) ((v ^ p : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((huv.pow_left p).pow_right p)
  obtain ⟨hΔ, _, htor, _, hmult⟩ := hdm _ _ _ hEqZ hUZ hVZ hcopZ
  rcases hpar with ⟨hu_odd, hv_odd, ha_even, h16⟩ | ⟨hu_e, hv_o, ha_o, h16u, hv1⟩ | ⟨hu_o, hv_e, ha_o, h16v, hu1⟩
  · exact h2 hs2 hs3 p u v a b hp hp5 hv hvu huv ha2 hb_lb hb_odd hb_mod hab hua hva
      hpa hpb hsupp hu_odd hv_odd ha_even h16 huv_eq hpow_eq hΔ htor hmult
  · exact h3 hs2 hs3 p u v a b hp hp5 hv hvu huv ha2 hb_lb hb_odd hb_mod hab hua hva
      hpa hpb hsupp ha_o (Or.inl ⟨hu_e, hv_o, h16u, hv1⟩) huv_eq hpow_eq hΔ htor hmult
  · exact h3 hs2 hs3 p u v a b hp hp5 hv hvu huv ha2 hb_lb hb_odd hb_mod hab hua hva
      hpa hpb hsupp ha_o (Or.inr ⟨hu_o, hv_e, h16v, hu1⟩) huv_eq hpow_eq hΔ htor hmult

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H3_R1
