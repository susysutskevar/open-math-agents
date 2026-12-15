import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H4.R1.H2.R1.H4.R1
-- Deploys the full Darmon-Merel/Bennett-Skinner (p, p, 4) -> (p, p, 2) modularity stack
-- (S2(Gamma0(2))=0, Frey curve E_DM2, and exact padicValNat serreConductor = 2 for all prime p >= 5).

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H4_R1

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
  (∀ p u v : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v →
    ∏ l ∈ (64 * (u ^ p) ^ 2 * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (64 * (u ^ p) ^ 2 * v ^ p)), l = 2)

def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p u v w : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v → u.Coprime v → u ^ p + v ^ p = w ^ 2 →
    (∏ l ∈ (64 * (u ^ p) ^ 2 * v ^ p).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l (64 * (u ^ p) ^ 2 * v ^ p)), l = 2) →
    ∀ E : WeierstrassCurve ℤ,
      E.Δ = 64 * ((u : ℤ) ^ p) ^ 2 * (v : ℤ) ^ p →
      E.c₄ = 16 * ((u : ℤ) ^ p + 4 * (v : ℤ) ^ p) →
      (∀ l : ℕ, l.Prime → l ≠ 2 →
        (¬ (l : ℤ) ∣ (u : ℤ) ^ p * (v : ℤ) ^ p → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (u : ℤ) ^ p * (v : ℤ) ^ p →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1.H4 := by
  intro h1 h2
  rcases h1 with ⟨hS2, hFrey, hCond⟩
  intro p u v a b hp hp5 hv hvu huv ha _ _ _ _ _ _ _ _ _ _ _ _ _ hsum hdiv
  have hu : 0 < u := lt_trans hv hvu
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd : u + v ∣ u ^ p + v ^ p := odd_add_dvd_pow_add_pow u v hp_odd
  have hpow_eq : u ^ p + v ^ p = (p ^ 2 * a ^ 2 * b ^ 2) ^ 2 := by
    have hmul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p := Nat.mul_div_cancel' hdvd
    rw [hdiv, hsum] at hmul
    calc u ^ p + v ^ p = p ^ 3 * a ^ 4 * (p * b ^ 4) := hmul.symm
      _ = (p ^ 2 * a ^ 2 * b ^ 2) ^ 2 := by ring
  have hZeq : (u : ℤ) ^ p + (v : ℤ) ^ p = ((p ^ 2 * a ^ 2 * b ^ 2 : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hpow_eq
  have hZcop : IsCoprime ((u : ℤ) ^ p) ((v : ℤ) ^ p) :=
    (Nat.isCoprime_iff_coprime.mpr huv).pow
  obtain ⟨E, hD, hc4, hsemi⟩ := hFrey ((u : ℤ) ^ p) ((v : ℤ) ^ p) ((p ^ 2 * a ^ 2 * b ^ 2 : ℕ) : ℤ) hZeq hZcop
  exact h2 hS2 p u v (p ^ 2 * a ^ 2 * b ^ 2) hp hp5 hu hv huv hpow_eq
    (hCond p u v hp hp5 hu hv) E hD hc4 hsemi

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H2_R1_H4_R1
