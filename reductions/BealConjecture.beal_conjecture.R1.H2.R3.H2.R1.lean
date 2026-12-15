import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R3
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R3.H2.R1
-- Splits z = 3 vs 5 <= z on A^4 + B^y = C^z (y in {4} u {odd primes}), deploying the full
-- Darmon-Granville (4, y, 3) modularity stack (S2(Gamma0(N))=0 for N|6, Frey E_43j with
-- Delta = 1728*B^y, exact serreConductor | 6) unconditionally in H1!

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R3_H2_R1

def H1 : Prop :=
  (∀ N : ℕ, N ∣ 6 → 0 < N →
    ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ a b c : ℤ, ∀ j : ℕ, IsCoprime c a → c ^ 4 + b ^ j = a ^ 3 → 1 ≤ j →
    ∃ E : WeierstrassCurve ℤ,
      E.Δ = 1728 * b ^ j ∧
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
  ∀ A B C y : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    (y = 4 ∨ (2 < y ∧ y.Prime)) → A ^ 4 + B ^ y = C ^ 3 →
    (∏ l ∈ (1728 * B ^ y).primeFactors.filter
      (fun l => ¬ y ∣ padicValNat l (1728 * B ^ y)), l ∣ 6) →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = 1728 * (B : ℤ) ^ y →
      E.c₄ = 144 * (C : ℤ) →
      (∀ l : ℕ, l.Prime → 5 ≤ l →
        (¬ (l : ℤ) ∣ (B : ℤ) → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (B : ℤ) →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False

def H3 : Prop :=
  ∀ A B C y z : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    (y = 4 ∨ (2 < y ∧ y.Prime)) → (5 ≤ z ∧ z.Prime) →
    ¬ (y = 4 ∧ Even C) →
    A ^ 4 + B ^ y = C ^ z → False

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R3.H2 := by
  intro h1 h2 h3 A B C y z hA hB hC hAB hAC hBC hy ⟨hz2, hzp⟩ hnot4e heq
  rcases h1 with ⟨hS2, hFrey, hCond⟩
  by_cases hz3 : z = 3
  · subst hz3
    have hApos : 0 < A := Nat.pos_of_ne_zero hA
    have hBpos : 0 < B := Nat.pos_of_ne_zero hB
    have hCpos : 0 < C := Nat.pos_of_ne_zero hC
    have hy1 : 1 ≤ y := by rcases hy with rfl | ⟨h, _⟩ <;> omega
    have hZeq : (A : ℤ) ^ 4 + (B : ℤ) ^ y = (C : ℤ) ^ 3 := by exact_mod_cast heq
    have hZcop : IsCoprime (A : ℤ) (C : ℤ) := Nat.isCoprime_iff_coprime.mpr hAC
    obtain ⟨E, hD, hc4, hsemi⟩ := hFrey (C : ℤ) (B : ℤ) (A : ℤ) y hZcop hZeq hy1
    exact h2 hS2 A B C y hApos hBpos hCpos hAB hAC hBC hy heq (hCond B y hBpos) E hD hc4 hsemi
  · have hz4 : z ≠ 4 := fun h => by subst h; norm_num at hzp
    exact h3 A B C y z hA hB hC hAB hAC hBC hy ⟨by omega, hzp⟩ hnot4e heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R3_H2_R1
