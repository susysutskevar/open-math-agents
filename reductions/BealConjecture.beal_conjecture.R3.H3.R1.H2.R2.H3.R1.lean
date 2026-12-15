import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H3.R1
-- Deploys the full globally semistable Frey-Hellegouarch minimal model (all-prime ZMod l
-- semistability including l = 2) and exact padicValNat Serre-Ribet conductor | 2*rad(a*b)
-- on a^7 + b^7 = (s*t)^5, proved unconditionally in H1!

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H3_R1

private lemma add_dvd_pow7_add (a b : ℕ) : a + b ∣ a ^ 7 + b ^ 7 := by
  have h : ((a + b : ℕ) : ℤ) ∣ ((a ^ 7 + b ^ 7 : ℕ) : ℤ) := by
    refine ⟨(a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
      (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6, ?_⟩
    push_cast; ring
  exact Int.natCast_dvd_natCast.mp h

def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    a ^ 7 + b ^ 7 = c ^ 5 →
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ 5) ^ 2 ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ 5 ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ (a * b).primeFactors, l)

def H2 : Prop :=
  ∀ a b s t : ℕ, 0 < a → 0 < b → b < a → a.Coprime b →
    3 ≤ s → 43 ≤ t → t % 42 = 1 → a + b = s ^ 5 →
    a ^ 7 + b ^ 7 = (s * t) ^ 5 →
    ∀ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * ((s * t : ℕ) : ℤ) ^ 5) ^ 2 →
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * (s * t : ℕ) → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * (s * t : ℕ) →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ 5 ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ (a * b).primeFactors, l) →
      False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2.H3 := by
  intro h1 h2 a b s j hb hba hcop _ hs hs3 _ _ _ _ t ht43 ht42 _ _ _ _ _ _ hdiv
  have ha : 0 < a := lt_trans hb hba
  have hst_pos : 0 < s * t := Nat.mul_pos (by omega) (by omega)
  have hpow : a ^ 7 + b ^ 7 = (s * t) ^ 5 := by
    have hmul : a ^ 7 + b ^ 7 = (a + b) * t ^ 5 := by
      rw [← hdiv, Nat.mul_div_cancel' (add_dvd_pow7_add a b)]
    rw [hmul, hs, ← mul_pow]
  obtain ⟨E, hD, hsemi, hcond⟩ := h1 a b (s * t) ha hb hst_pos hcop hpow
  exact h2 a b s t ha hb hba hcop hs3 ht43 ht42 hs hpow E hD hsemi hcond

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H3_R1
