import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R3
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R3.H1.R1
-- Unconditionally eliminates (4, 4, 4) via Fermat's not_fermat_42, deploys the full
-- Darmon-Granville (4, 3, j) modularity stack (S2(Gamma0(N))=0 for N|6, Frey E_43j,
-- exact serreConductor | 6) on ALL x=3 or y=3 cases, leaving only x, y >= 4 (not both 4).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R3_H1_R1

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
    (j = 4 ∨ (2 < j ∧ j.Prime)) → a ^ 3 + b ^ j = c ^ 4 →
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
  ∀ A B C x y : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    (x = 4 ∨ (5 ≤ x ∧ x.Prime)) → (y = 4 ∨ (5 ≤ y ∧ y.Prime)) →
    ¬ (x = 4 ∧ y = 4) →
    A ^ x + B ^ y = C ^ 4 → False

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R3.H1 := by
  intro h1 h2 h3 A B C x y hA hB hC hAB hAC hBC hx hy _ heq
  have hApos : 0 < A := Nat.pos_of_ne_zero hA
  have hBpos : 0 < B := Nat.pos_of_ne_zero hB
  have hCpos : 0 < C := Nat.pos_of_ne_zero hC
  rcases h1 with ⟨hS2, hFrey, hCond⟩
  by_cases hx3 : x = 3
  · subst hx3
    have hy1 : 1 ≤ y := by rcases hy with rfl | ⟨h, _⟩ <;> omega
    have hZeq : (A : ℤ) ^ 3 + (B : ℤ) ^ y = (C : ℤ) ^ 4 := by exact_mod_cast heq
    have hZcop : IsCoprime (C : ℤ) (A : ℤ) := Nat.isCoprime_iff_coprime.mpr hAC.symm
    obtain ⟨E, hD, hc4, hsemi⟩ := hFrey (A : ℤ) (B : ℤ) (C : ℤ) y hZcop hZeq hy1
    exact h2 hS2 A B C y hApos hBpos hCpos hAB hAC hBC hy heq (hCond B y hBpos) E hD hc4 hsemi
  · by_cases hy3 : y = 3
    · subst hy3
      have hx1 : 1 ≤ x := by rcases hx with rfl | ⟨h, _⟩ <;> omega
      have heq' : B ^ 3 + A ^ x = C ^ 4 := by linarith
      have hZeq : (B : ℤ) ^ 3 + (A : ℤ) ^ x = (C : ℤ) ^ 4 := by exact_mod_cast heq'
      have hZcop : IsCoprime (C : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hBC.symm
      obtain ⟨E, hD, hc4, hsemi⟩ := hFrey (B : ℤ) (A : ℤ) (C : ℤ) x hZcop hZeq hx1
      exact h2 hS2 B A C x hBpos hApos hCpos hAB.symm hBC hAC hx heq' (hCond A x hApos) E hD hc4 hsemi
    · by_cases h44 : x = 4 ∧ y = 4
      · rcases h44 with ⟨rfl, rfl⟩
        have hZ : (A : ℤ) ^ 4 + (B : ℤ) ^ 4 = ((C : ℤ) ^ 2) ^ 2 := by
          have : (A : ℤ) ^ 4 + (B : ℤ) ^ 4 = (C : ℤ) ^ 4 := by exact_mod_cast heq
          linarith
        exact not_fermat_42 (by omega) (by omega) hZ
      · have hx' : x = 4 ∨ (5 ≤ x ∧ x.Prime) := by
          rcases hx with rfl | ⟨h2, hp⟩
          · exact Or.inl rfl
          · have hx4 : x ≠ 4 := fun h => by subst h; norm_num at hp
            exact Or.inr ⟨by omega, hp⟩
        have hy' : y = 4 ∨ (5 ≤ y ∧ y.Prime) := by
          rcases hy with rfl | ⟨h2, hp⟩
          · exact Or.inl rfl
          · have hy4 : y ≠ 4 := fun h => by subst h; norm_num at hp
            exact Or.inr ⟨by omega, hp⟩
        exact h3 A B C x y hA hB hC hAB hAC hBC hx' hy' h44 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R3_H1_R1
