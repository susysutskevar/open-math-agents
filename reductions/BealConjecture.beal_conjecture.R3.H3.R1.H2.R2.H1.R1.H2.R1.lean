import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H1.R1.H2.R1
-- Deploys the full Darmon-Merel/Bennett-Skinner (7, 7, 4) -> (7, 7, 2) modularity stack
-- (S2(Gamma0(2))=0, Frey curve E_DM2, and exact padicValNat serreConductor = 2) on H2.

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H1_R1_H2_R1

private lemma odd_add_dvd_pow_add_pow (u v : ℕ) {p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hZ : ((u : ℤ) + (v : ℤ)) ∣ (u : ℤ) ^ p + (v : ℤ) ^ p := by
    have h1 := hp.nat_add_dvd_pow_add_pow u v
    exact_mod_cast h1
  exact_mod_cast hZ

def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ U V w : ℤ, U + V = w ^ 2 → IsCoprime U V →
    ∃ E : WeierstrassCurve ℤ,
      E.Δ = 64 * U ^ 2 * V ∧
      E.c₄ = 16 * (U + 4 * V) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 →
        (¬ (l : ℤ) ∣ U * V → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ U * V →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))) ∧
  (∀ u v : ℕ, 0 < u → 0 < v →
    ∏ l ∈ (64 * (u ^ 7) ^ 2 * v ^ 7).primeFactors.filter
      (fun l => ¬ 7 ∣ padicValNat l (64 * (u ^ 7) ^ 2 * v ^ 7)), l = 2)

def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v → u ^ 7 + v ^ 7 = w ^ 2 →
    (∏ l ∈ (64 * (u ^ 7) ^ 2 * v ^ 7).primeFactors.filter
      (fun l => ¬ 7 ∣ padicValNat l (64 * (u ^ 7) ^ 2 * v ^ 7)), l = 2) →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = 64 * ((u : ℤ) ^ 7) ^ 2 * (v : ℤ) ^ 7 →
      E.c₄ = 16 * ((u : ℤ) ^ 7 + 4 * (v : ℤ) ^ 7) →
      (∀ l : ℕ, l.Prime → l ≠ 2 →
        (¬ (l : ℤ) ∣ (u : ℤ) ^ 7 * (v : ℤ) ^ 7 → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (u : ℤ) ^ 7 * (v : ℤ) ^ 7 →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hS2, hFrey, hCond⟩
  intro a b s j hb hba hab _ hab_eq
  intros
  intro hdiv
  have ha_pos : 0 < a := lt_trans hb hba
  have hdvd : a + b ∣ a ^ 7 + b ^ 7 := odd_add_dvd_pow_add_pow a b (by decide)
  have hpow_eq : a ^ 7 + b ^ 7 = ((s * (s ^ 6 - 7 * j)) ^ 2) ^ 2 := by
    have hmul : (a + b) * ((a ^ 7 + b ^ 7) / (a + b)) = a ^ 7 + b ^ 7 := Nat.mul_div_cancel' hdvd
    rw [hdiv, hab_eq] at hmul
    calc a ^ 7 + b ^ 7 = s ^ 4 * (s ^ 6 - 7 * j) ^ 4 := hmul.symm
      _ = ((s * (s ^ 6 - 7 * j)) ^ 2) ^ 2 := by ring
  have hZeq : (a : ℤ) ^ 7 + (b : ℤ) ^ 7 = (((s * (s ^ 6 - 7 * j)) ^ 2 : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hpow_eq
  have hZcop : IsCoprime ((a : ℤ) ^ 7) ((b : ℤ) ^ 7) :=
    (Nat.isCoprime_iff_coprime.mpr hab).pow
  obtain ⟨E, hD, hc4, hsemi⟩ :=
    hFrey ((a : ℤ) ^ 7) ((b : ℤ) ^ 7) (((s * (s ^ 6 - 7 * j)) ^ 2 : ℕ) : ℤ) hZeq hZcop
  exact h2 hS2 a b ((s * (s ^ 6 - 7 * j)) ^ 2) ha_pos hb hab hpow_eq (hCond a b ha_pos hb)
    E hD hc4 hsemi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H1_R1_H2_R1
