import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H2.R1.H4.R1.H2.R1.H2.R1
-- Splits odd prime exponent r into r = 3 (closed unconditionally by H1: a^4 + b^4 != c^3 via Z[i] descent)
-- and 5 <= r (H2).

namespace OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a ^ 4 + b ^ 4 ≠ c ^ 3

def H2 : Prop :=
  ∀ a b c r : ℕ, 0 < a → a < b → 2993 ≤ c → ¬ 17 ∣ c →
    a.Coprime b → a.Coprime c → b.Coprime c → r.Prime → 5 ≤ r → Odd r →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    c % 16 = 1 → (¬ ∃ m : ℕ, c = m ^ 2) →
    (∀ q : ℕ, q.Prime → q ∣ c → 41 ≤ q ∧ q % 8 = 1 ∧ q ≠ 29) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 41 ≤ p ∧ 73 ≤ q ∧ p < q ∧ p ∣ c ∧ q ∣ c) →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) →
    c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    a ^ 4 + b ^ 4 ≠ c ^ r

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2
  intro a b c r ha hab hc h17n hcop hac hbc hr hrodd hpar hc16 hnsq hqall hpq h5 h13 h17 h29
  by_cases hr3 : r = 3
  · subst hr3
    exact h1 a b c ha (lt_trans ha hab) hcop
  · have hr5 : 5 ≤ r := by
      have h2le := hr.two_le
      have hodd : r % 2 = 1 := Nat.odd_iff.mp hrodd
      omega
    exact h2 a b c r ha hab hc h17n hcop hac hbc hr hr5 hrodd hpar hc16 hnsq hqall hpq h5 h13 h17 h29

end OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1_H2_R1
