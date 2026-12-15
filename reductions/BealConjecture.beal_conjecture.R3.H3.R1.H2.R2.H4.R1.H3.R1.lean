import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H4.R1.H3.R1
-- Deploys the full globally semistable Frey-Hellegouarch minimal model (all-prime ZMod l
-- semistability including l = 2) and exact padicValNat Serre-Ribet conductor | 2*rad(a*b)
-- on a^7 + b^7 = (s*t)^r (11 <= r prime), proved unconditionally in H1!

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1_H3_R1

private lemma add_dvd_pow7_add (a b : ℕ) : a + b ∣ a ^ 7 + b ^ 7 := by
  have h : ((a + b : ℕ) : ℤ) ∣ ((a ^ 7 + b ^ 7 : ℕ) : ℤ) := by
    refine ⟨(a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
      (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6, ?_⟩
    push_cast; ring
  exact Int.natCast_dvd_natCast.mp h

def H1 : Prop :=
  ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    a ^ 7 + b ^ 7 = c ^ r →
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ r) ^ 2 ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ r ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ (a * b).primeFactors, l)

def H2 : Prop :=
  ∀ a b r s t : ℕ, 0 < a → 0 < b → b < a → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    0 < s * t → a + b = s ^ r →
    (2 ∣ s ∧ 6 ≤ s ∧ 30199 ≤ t ∧ t % 168 = 127 ∧ 2048 ∣ a + b) →
    a ^ 7 + b ^ 7 = (s * t) ^ r →
    ∀ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * ((s * t : ℕ) : ℤ) ^ r) ^ 2 →
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * (s * t : ℕ) → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * (s * t : ℕ) →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ r ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ (a * b).primeFactors, l) →
      False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1.H3 := by
  intro h1 h2 a b r s j hb hba hcop hrP hrO hr11 hn7ab hs h2s hs6ge hj hcop_as hcop_bs hn7s t htbig ht168 hcop_st hn7t h2048 hrj7 hn3j h3pin hsupp hgap hs6 h7jb hb2r hdiff hfac hwit heq
  have hpow : a ^ 7 + b ^ 7 = (s * t) ^ r := by
    have hmul : a ^ 7 + b ^ 7 = (a + b) * t ^ r := by
      rw [← heq, Nat.mul_div_cancel' (add_dvd_pow7_add a b)]
    rw [hmul, hs, ← mul_pow]
  have hst_pos : 0 < s * t := by
    have hs_pos : 0 < s := by omega
    have ht_pos : 0 < t := by omega
    exact Nat.mul_pos hs_pos ht_pos
  obtain ⟨E, hD, hsemi, hcond⟩ := h1 a b (s * t) r (by omega) hb hst_pos hcop hrP hrO hr11 hpow
  exact h2 a b r s t (by omega) hb hba hcop hrP hrO hr11 (by omega) hs ⟨h2s, hs6ge, htbig, ht168, h2048⟩ hpow E hD hsemi hcond

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1_H3_R1
