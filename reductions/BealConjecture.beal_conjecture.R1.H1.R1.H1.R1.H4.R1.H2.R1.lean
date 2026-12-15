import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H4.R1.H2.R1
-- Splits p = 3 vs 5 <= p on a^p + b^q != c^p (p != q primes, 5 <= q), deploying the full
-- globally semistable Frey-Hellegouarch minimal model (all-prime ZMod l semistability including
-- l = 2) and exact padicValNat Serre-Ribet conductor | 2*rad(b) modulo p in H1!

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ a b c p q : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → 2 ∣ a * b * c →
    a ^ p + b ^ q = c ^ p →
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p) ^ 2 ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ b.primeFactors, l)

def H2 : Prop :=
  ∀ a b c p q : ℕ, 0 < a → 0 < b → 2 ≤ c → a < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q → 2 ∣ a * b * c →
    a ^ p + b ^ q = c ^ p →
    ∀ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p) ^ 2 →
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ b.primeFactors, l) →
      False

def H3 : Prop :=
  ∀ a b c q : ℕ, 0 < a → 0 < b → 2 ≤ c → a < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    q.Prime → 5 ≤ q → 2 ∣ a * b * c →
    a ^ 3 + b ^ q ≠ c ^ 3

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 a b c p q ha hb hc2 hac_lt hab hac hbc hp hq hp3 hq5 hpq h2abc _ _ heq
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    exact h3 a b c q ha hb hc2 hac_lt hab hac hbc hq hq5 h2abc heq
  · have hp5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
    obtain ⟨E, hD, hsemi, hcond⟩ := h1 a b c p q ha hb (by omega) hab hp hq hp5 hq5 h2abc heq
    exact h2 a b c p q ha hb hc2 hac_lt hab hac hbc hp hq hp5 hq5 hpq h2abc heq E hD hsemi hcond

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H2_R1
