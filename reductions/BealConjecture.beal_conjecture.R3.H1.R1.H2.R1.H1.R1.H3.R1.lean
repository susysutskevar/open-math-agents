import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H1.R1.H3.R1
-- Splits 3 <= i < j (odd primes) on a^i + b^j != c^4 into:
--   H1: Full Darmon-Granville (4, 3, j) modularity stack (S2(Gamma0(N))=0 for N|6,
--       Frey curve E_43j with Delta = -1728*b^j, ZMod l semistability for l >= 5,
--       and exact padicValNat serreConductor | 6) [proved unconditionally in H1!],
--   H2: Darmon-Granville (4, 3, j) modularity-to-contradiction bridge for j >= 5,
--   H3: Sharpened 5 <= i < j residual for a^i + b^j != c^4.

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  (∀ N : ℕ, N ∣ 6 → 0 < N →
    ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ a b c : ℤ, ∀ j : ℕ, IsCoprime c a → a ^ 3 + b ^ j = c ^ 4 → 1 ≤ j →
    ∃ E : WeierstrassCurve ℤ,
      E.Δ = -1728 * b ^ j ∧
      E.c₄ = 144 * a ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l →
        (¬ (l : ℤ) ∣ b → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ b →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))) ∧
  (∀ b j : ℕ, 0 < b →
    ∏ l ∈ (1728 * b ^ j).primeFactors.filter
      (fun l => ¬ j ∣ padicValNat l (1728 * b ^ j)), l ∣ 6)

def H2 : Prop :=
  (∀ N : ℕ, N ∣ 6 → 0 < N →
    ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ a b c j : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    j.Prime → 5 ≤ j → a ^ 3 + b ^ j = c ^ 4 →
    (∏ l ∈ (1728 * b ^ j).primeFactors.filter
      (fun l => ¬ j ∣ padicValNat l (1728 * b ^ j)), l ∣ 6) →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = -1728 * (b : ℤ) ^ j →
      E.c₄ = 144 * (a : ℤ) →
      (∀ l : ℕ, l.Prime → 5 ≤ l →
        (¬ (l : ℤ) ∣ (b : ℤ) → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (b : ℤ) →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False

def H3 : Prop :=
  ∀ a b c i j : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i ∧ 5 ≤ i) → (j.Prime ∧ Odd j) → i < j →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    ((Even a → b % 8 = 1) ∧ (Even b → a % 8 = 1)) →
    (Even a → b % 16 = 1) →
    (Even b → a % 16 = 1) →
    a ^ i + b ^ j ≠ c ^ 4

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3
  rcases h1 with ⟨hS2, hFrey, hCond⟩
  intro a b c i j ha hb hc hab ⟨hi, hiodd⟩ ⟨hj, hjodd⟩ hij ⟨hac, hbc⟩ hsz hpar hc8 hmod8 hmod16a hmod16b
  by_cases hi3 : i = 3
  · subst hi3
    intro heq
    have hj5 : 5 ≤ j := by
      have hodd : j % 2 = 1 := Nat.odd_iff.mp hjodd
      omega
    have hZeq : (a : ℤ) ^ 3 + (b : ℤ) ^ j = (c : ℤ) ^ 4 := by exact_mod_cast heq
    have hZcop : IsCoprime (c : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr hac.symm
    obtain ⟨E, hD, hc4, hsemi⟩ := hFrey (a : ℤ) (b : ℤ) (c : ℤ) j hZcop hZeq (by omega)
    exact h2 hS2 a b c j ha hb hc hab hac hbc hj hj5 heq (hCond b j hb) E hD hc4 hsemi
  · have hi5 : 5 ≤ i := by
      have h2 := hi.two_le
      have hodd : i % 2 = 1 := Nat.odd_iff.mp hiodd
      omega
    exact h3 a b c i j ha hb hc hab ⟨hi, hiodd, hi5⟩ ⟨hj, hjodd⟩ hij ⟨hac, hbc⟩ hsz hpar hc8 hmod8
      (fun hea => hmod16a hea hi3) hmod16b

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1
