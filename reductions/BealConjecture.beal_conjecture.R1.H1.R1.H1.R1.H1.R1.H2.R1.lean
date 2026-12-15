import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Deploys the full Wiles-Frey-Hellegouarch-Ribet-Serre modularity stack (S2(Gamma0(2))=0,
-- globally semistable freyMinimal at ALL primes including l=2, exact Serre conductor = 2)
-- directly on Case I FLT (197 <= p prime, Even a).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ p a b c : ℕ, p.Prime → 11 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → 2 ∣ a * b * c → a ^ p + b ^ p = c ^ p →
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p) ^ 2 ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l = 2))

def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p a b c : ℕ, p.Prime → 197 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → Even a → ¬ p ∣ a * b * c →
    a ^ p + b ^ p = c ^ p →
    ∀ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ p * (c : ℤ) ^ p) ^ 2 →
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l = 2) →
      False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hS2, hFrey⟩
  intro p a b c s t u x v y hp hp197 _ _ _ _ _ _ ha hb hac_lt _ hab hac hbc hnp haE
  intros
  intro heq
  have hc : 0 < c := lt_trans ha hac_lt
  have h2abc : 2 ∣ a * b * c := by
    rcases haE with ⟨k, rfl⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨k, by ring⟩ b) c
  obtain ⟨E, hD, hsemi, hcond⟩ := hFrey p a b c hp (by omega) ha hb hc hab h2abc heq
  exact h2 hS2 p a b c hp hp197 ha hb hc hab hac hbc haE hnp heq E hD hsemi hcond

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H2_R1
