import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H2.R1.H2.R1.H4.R1
-- Deploys the full Darmon-Merel (23, 23, 3) modularity stack (S2(Gamma0(N))=0 for N|6,
-- Frey curve E_DM3, and exact padicValNat serreConductor | 6) on H4.

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  (∀ N : ℕ, N ∣ 6 → 0 < N →
    ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ U V w : ℤ, U + V = w ^ 3 → IsCoprime U V →
    ∃ E : WeierstrassCurve ℤ,
      E.Δ = 6912 * U * V ∧
      E.c₄ = 144 * w ^ 2 ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 →
        (¬ (l : ℤ) ∣ U * V → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ U * V →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))) ∧
  (∀ u v : ℕ, 0 < u → 0 < v →
    ∏ l ∈ (6912 * u ^ 23 * v ^ 23).primeFactors.filter
      (fun l => ¬ 23 ∣ padicValNat l (6912 * u ^ 23 * v ^ 23)), l ∣ 6)

def H2 : Prop :=
  (∀ N : ℕ, N ∣ 6 → 0 < N →
    ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ X Y Z : ℤ, X ≠ 0 → Y ≠ 0 → 0 < X + Y → 0 < Z → IsCoprime X Y → (23 : ℤ) ^ 2 ∣ X + Y →
    X ^ 23 + Y ^ 23 = Z ^ 3 →
    (∏ l ∈ (6912 * X.natAbs ^ 23 * Y.natAbs ^ 23).primeFactors.filter
      (fun l => ¬ 23 ∣ padicValNat l (6912 * X.natAbs ^ 23 * Y.natAbs ^ 23)), l ∣ 6) →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = 6912 * X ^ 23 * Y ^ 23 →
      E.c₄ = 144 * Z ^ 2 →
      (∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 →
        (¬ (l : ℤ) ∣ X ^ 23 * Y ^ 23 → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ X ^ 23 * Y ^ 23 →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1.H4 := by
  intro h1 h2
  rcases h1 with ⟨hS2, hFrey, hCond⟩
  intro X Y Z hX hY hXY hZ hcop hram _ heq
  have hXpos : 0 < X.natAbs := Int.natAbs_pos.mpr hX
  have hYpos : 0 < Y.natAbs := Int.natAbs_pos.mpr hY
  obtain ⟨E, hD, hc4, hsemi⟩ := hFrey (X ^ 23) (Y ^ 23) Z heq hcop.pow
  exact h2 hS2 X Y Z hX hY hXY hZ hcop hram heq (hCond X.natAbs Y.natAbs hXpos hYpos)
    E (by simpa [mul_assoc] using hD) hc4 hsemi

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1_H4_R1
