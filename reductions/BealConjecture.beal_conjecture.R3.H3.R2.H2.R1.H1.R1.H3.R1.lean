import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H1.R1.H3.R1
-- Deploys the full Darmon-Merel (p, p, 3) modularity stack (S2(Gamma0(N)) = 0 for all N | 6,
-- Darmon-Merel Frey curve E_DM3, and exact padicValNat serreConductor | 6) on H3 (p >= 11).

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H1_R1_H3_R1

private lemma odd_add_dvd_pow_add_pow (u v : ℕ) {p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hZ : ((u : ℤ) + (v : ℤ)) ∣ (u : ℤ) ^ p + (v : ℤ) ^ p := by
    have h1 := hp.nat_add_dvd_pow_add_pow u v
    exact_mod_cast h1
  exact_mod_cast hZ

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
  (∀ p u v : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v →
    ∏ l ∈ (6912 * u ^ p * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (6912 * u ^ p * v ^ p)), l ∣ 6)

def H2 : Prop :=
  (∀ N : ℕ, N ∣ 6 → 0 < N →
    ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p u v w : ℕ, p.Prime → 11 ≤ p → 0 < u → 0 < v → u.Coprime v → u ^ p + v ^ p = w ^ 3 →
    (∏ l ∈ (6912 * u ^ p * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (6912 * u ^ p * v ^ p)), l ∣ 6) →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = 6912 * (u : ℤ) ^ p * (v : ℤ) ^ p →
      E.c₄ = 144 * (w : ℤ) ^ 2 →
      (∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 →
        (¬ (l : ℤ) ∣ (u : ℤ) ^ p * (v : ℤ) ^ p → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (u : ℤ) ^ p * (v : ℤ) ^ p →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2
  rcases h1 with ⟨hS2, hFrey, hCond⟩
  intro p u v a b hp hp11 hv hvu huv _ _ _ _ _ _ _ _ _ _ _ _ _ huv_eq _ _ hdiv
  have hu_pos : 0 < u := lt_trans hv hvu
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd : u + v ∣ u ^ p + v ^ p := odd_add_dvd_pow_add_pow u v hp_odd
  have hpow_eq : u ^ p + v ^ p = (a * b) ^ 3 := by
    have hmul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p := Nat.mul_div_cancel' hdvd
    rw [hdiv, huv_eq] at hmul
    calc u ^ p + v ^ p = a ^ 3 * b ^ 3 := hmul.symm
      _ = (a * b) ^ 3 := by ring
  have hZeq : (u : ℤ) ^ p + (v : ℤ) ^ p = ((a * b : ℕ) : ℤ) ^ 3 := by exact_mod_cast hpow_eq
  have hZcop : IsCoprime ((u : ℤ) ^ p) ((v : ℤ) ^ p) :=
    (Nat.isCoprime_iff_coprime.mpr huv).pow
  obtain ⟨E, hD, hc4, hsemi⟩ := hFrey ((u : ℤ) ^ p) ((v : ℤ) ^ p) ((a * b : ℕ) : ℤ) hZeq hZcop
  exact h2 hS2 p u v (a * b) hp hp11 hu_pos hv huv hpow_eq
    (hCond p u v hp (by omega) hu_pos hv) E hD hc4 hsemi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H1_R1_H3_R1
