import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Proof of BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1
-- Unconditional proof of global all-prime semistability (including l = 2) of the minimal
-- Frey-Hellegouarch curve for a^p + b^q = c^p (5 <= p, 5 <= q primes) and exact Serre-Ribet
-- conductor divisibility serreConductor | 2*rad(b) modulo p.

namespace BealGlobalSemistability

def freyCurve (A B : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := B - A, a₃ := 0, a₄ := -(A * B), a₆ := 0 }

/-- Globally minimal Frey-Hellegouarch model over `ℤ` when `4 ∣ (B - A - 1)` and `16 ∣ B`. -/
def freyMinimal (A B : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 1, a₂ := (B - A - 1) / 4, a₃ := 0, a₄ := -(A * (B / 16)), a₆ := 0 }

lemma freyMinimal_c4 (A B : ℤ) (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    (freyMinimal A B).c₄ = A ^ 2 + A * B + B ^ 2 := by
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [freyMinimal, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha2, hb16]
  rw [hm, hA]; ring

lemma freyMinimal_Δ (A B C : ℤ) (hABC : A + B = C)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    256 * (freyMinimal A B).Δ = (A * B * C) ^ 2 := by
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [freyMinimal, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha2, hb16]
  rw [← hABC, hm, hA]; ring

/-- Exact `ℚ`-isomorphism between `freyCurve A B` and `freyMinimal A B` via `VariableChange ℚ`. -/
theorem freyMinimal_iso_freyCurve_Q (A B : ℤ) (hA4 : (4 : ℤ) ∣ A + 1) (hB16 : (16 : ℤ) ∣ B) :
    let ch : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 (2 : ℚ) (by norm_num), 0, 1, 0⟩
    ch • ((freyCurve A B).baseChange ℚ) = (freyMinimal A B).baseChange ℚ := by
  intro ch
  obtain ⟨k, hk⟩ := hA4
  obtain ⟨m, hm⟩ := hB16
  have hA : A = 4 * k - 1 := by linarith
  have ha2 : (B - A - 1) / 4 = 4 * m - k := by
    rw [hm, hA]
    have : (16 * m - (4 * k - 1) - 1) = 4 * (4 * m - k) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb16 : B / 16 = m := by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  have huinv : ((ch.u⁻¹ : ℚˣ) : ℚ) = (2 : ℚ)⁻¹ := by simp [ch]
  ext
  · simp [WeierstrassCurve.variableChange_a₁, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange]
  · simp [WeierstrassCurve.variableChange_a₂, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange, ha2]
    rw [hm, hA]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    ring
  · simp [WeierstrassCurve.variableChange_a₃, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange]
  · simp [WeierstrassCurve.variableChange_a₄, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange, hb16, hm]
    ring
  · simp [WeierstrassCurve.variableChange_a₆, huinv, ch, freyCurve, freyMinimal,
      WeierstrassCurve.baseChange]

/-- Exact multiplicative (nodal, semistable) reduction at `l = 2` whenever `A ≡ -1 (mod 4)` and `32 ∣ B`
(holds for all `B = b^p` with `2 ∣ b, p ≥ 5`). -/
theorem freyMinimal_multiplicative_at_two (A B C : ℤ) (hABC : A + B = C)
    (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B) :
    ((freyMinimal A B).baseChange (ZMod 2)).Δ = 0 ∧
    ((freyMinimal A B).baseChange (ZMod 2)).c₄ ≠ 0 := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
  have hΔ := freyMinimal_Δ A B C hABC hA4 hB16
  have hc4 := freyMinimal_c4 A B hA4 hB16
  obtain ⟨m, hm⟩ := hB32
  obtain ⟨k, hk⟩ := hA4
  have hA : A = 4 * k - 1 := by linarith
  constructor
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ]
    have h2Δ : (2 : ℤ) ∣ (freyMinimal A B).Δ := by
      have hsq : (A * B * C) ^ 2 = 256 * (4 * (A * m * C) ^ 2) := by rw [hm]; ring
      have hΔeq : (freyMinimal A B).Δ = 4 * (A * m * C) ^ 2 := by linarith
      exact ⟨2 * (A * m * C) ^ 2, by linarith⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2Δ
  · unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_c₄, hc4]
    intro h0
    have h2 : (2 : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    obtain ⟨t, ht⟩ := h2
    rw [hA, hm] at ht
    ring_nf at ht
    omega

/-- **Complete Global Semistability Theorem (All Primes `l`, Including `l = 2`):**
For coprime `A + B = C` with `A ≡ -1 (mod 4)` and `32 ∣ B`, the minimal Frey-Hellegouarch curve
`freyMinimal A B` has good reduction at every prime `l ∤ A * B * C` and multiplicative (nodal)
reduction at every prime `l ∣ A * B * C` (including `l = 2`)! -/
theorem freyMinimal_globally_semistable (A B C : ℤ) (hABC : A + B = C)
    (hcop : IsCoprime A B) (hA4 : (4 : ℤ) ∣ A + 1) (hB32 : (32 : ℤ) ∣ B)
    {l : ℕ} (hl : l.Prime) :
    (¬ (l : ℤ) ∣ A * B * C → ((freyMinimal A B).baseChange (ZMod l)).Δ ≠ 0) ∧
    ((l : ℤ) ∣ A * B * C →
      ((freyMinimal A B).baseChange (ZMod l)).Δ = 0 ∧
      ((freyMinimal A B).baseChange (ZMod l)).c₄ ≠ 0) := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by norm_num) hB32
  have hΔ := freyMinimal_Δ A B C hABC hA4 hB16
  have hc4 := freyMinimal_c4 A B hA4 hB16
  by_cases hl2 : l = 2
  · subst hl2
    have h2prod : (2 : ℤ) ∣ A * B * C :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (by norm_num) hB32) A) C
    exact ⟨fun hnd => (hnd h2prod).elim, fun _ => freyMinimal_multiplicative_at_two A B C hABC hA4 hB32⟩
  · have : Fact l.Prime := ⟨hl⟩
    have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    have hl_not256 : ¬ (l : ℤ) ∣ 256 := by
      intro h; have h1 : l ∣ 2 ^ 8 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h1); have := hl.two_le; omega
    constructor
    · intro hndvd
      unfold WeierstrassCurve.baseChange
      rw [WeierstrassCurve.map_Δ]
      intro h0
      have hlΔ : (l : ℤ) ∣ (freyMinimal A B).Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
      have hlsq : (l : ℤ) ∣ (A * B * C) ^ 2 := hΔ ▸ dvd_mul_of_dvd_right hlΔ 256
      exact hndvd (hlZ.dvd_of_dvd_pow hlsq)
    · intro hdvd
      constructor
      · unfold WeierstrassCurve.baseChange
        rw [WeierstrassCurve.map_Δ]
        have hl256Δ : (l : ℤ) ∣ 256 * (freyMinimal A B).Δ := hΔ ▸ dvd_pow hdvd (by norm_num)
        have hlΔ : (l : ℤ) ∣ (freyMinimal A B).Δ := (hlZ.dvd_or_dvd hl256Δ).resolve_left hl_not256
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hlΔ
      · unfold WeierstrassCurve.baseChange
        rw [WeierstrassCurve.map_c₄, hc4]
        intro h0
        have hlq : (l : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h0
        rcases hlZ.dvd_or_dvd hdvd with hlAB | hlC
        · rcases hlZ.dvd_or_dvd hlAB with hlA | hlB
          · have hlB2 : (l : ℤ) ∣ B ^ 2 := by
              rw [show B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) by ring]
              exact dvd_sub hlq (dvd_mul_of_dvd_left hlA _)
            exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA (hlZ.dvd_of_dvd_pow hlB2))
          · have hlA2 : (l : ℤ) ∣ A ^ 2 := by
              rw [show A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) by ring]
              exact dvd_sub hlq (dvd_mul_of_dvd_left hlB _)
            exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlA2) hlB)
        · have hlAB' : (l : ℤ) ∣ A * B := by
            rw [show A * B = C ^ 2 - (A ^ 2 + A * B + B ^ 2) by rw [← hABC]; ring]
            exact dvd_sub (dvd_pow hlC (by norm_num)) hlq
          rcases hlZ.dvd_or_dvd hlAB' with hlA | hlB
          · exact hlZ.not_isUnit (hcop.isUnit_of_dvd' hlA (by rw [show B = C - A by linarith]; exact dvd_sub hlC hlA))
          · exact hlZ.not_isUnit (hcop.isUnit_of_dvd' (by rw [show A = C - B by linarith]; exact dvd_sub hlC hlB) hlB)

end BealGlobalSemistability



namespace BealAG6FreyPQP

open WeierstrassCurve BealGlobalSemistability

private lemma prime_dvd_mul_pow_iff {l : ℕ} (hl : l.Prime) {a b c p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (l : ℤ) ∣ (a : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p ↔ (l : ℤ) ∣ (a : ℤ) * b * c := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  constructor
  · intro h
    rcases hlZ.dvd_or_dvd h with hab | hcp
    · rcases hlZ.dvd_or_dvd hab with hap | hbq
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hlZ.dvd_of_dvd_pow hap) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hlZ.dvd_of_dvd_pow hbq) _) _
    · exact dvd_mul_of_dvd_right (hlZ.dvd_of_dvd_pow hcp) _
  · intro h
    rcases hlZ.dvd_or_dvd h with hab | hc
    · rcases hlZ.dvd_or_dvd hab with ha | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow ha (by omega)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hb (by omega)) _) _
    · exact dvd_mul_of_dvd_right (dvd_pow hc (by omega)) _

private lemma serre_conductor_dvd_two_rad_b {a b c p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {E : WeierstrassCurve ℤ}
    (hD : 256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p) ^ 2) :
    ∏ l ∈ E.Δ.natAbs.primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l ∣
        2 * ∏ l ∈ b.primeFactors, l := by
  have hDnat : 256 * E.Δ.natAbs = (a ^ p * b ^ q * c ^ p) ^ 2 := by
    have h := congrArg Int.natAbs hD
    rw [Int.natAbs_mul, Int.natAbs_pow] at h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hsub : E.Δ.natAbs.primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs) ⊆ insert 2 b.primeFactors := by
    intro l hl
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hl
    rcases hl with ⟨⟨hlp, -, hDne⟩, hndvd_p⟩
    by_cases hl2 : l = 2
    · subst hl2; exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      rw [Nat.mem_primeFactors]
      refine ⟨hlp, ?_, by positivity⟩
      by_contra hlb
      haveI : Fact l.Prime := ⟨hlp⟩
      have hl_not256 : ¬ l ∣ 256 := by
        intro h
        have hpow : l ∣ 2 ^ 8 := by simpa using h
        exact hl2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow hpow))
      have hl_notbq : ¬ l ∣ b ^ q := fun h => hlb (hlp.dvd_of_dvd_pow h)
      have hval1 : padicValNat l (256 * E.Δ.natAbs) = padicValNat l E.Δ.natAbs := by
        rw [padicValNat.mul (by positivity) hDne, padicValNat.eq_zero_of_not_dvd hl_not256, zero_add]
      have hval2 : padicValNat l ((a ^ p * b ^ q * c ^ p) ^ 2) =
          2 * (p * padicValNat l a + p * padicValNat l c) := by
        rw [padicValNat.pow, padicValNat.mul (by positivity) (by positivity),
            padicValNat.mul (by positivity) (by positivity),
            padicValNat.eq_zero_of_not_dvd hl_notbq, add_zero, padicValNat.pow, padicValNat.pow]
      have hval : padicValNat l E.Δ.natAbs = p * (2 * (padicValNat l a + padicValNat l c)) := by
        rw [← hval1, hDnat, hval2]; ring
      exact hndvd_p (by rw [hval]; exact dvd_mul_right p _)
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun l : ℕ => l) hsub
  have h2 : (∏ l ∈ insert 2 b.primeFactors, l) ∣ 2 * ∏ l ∈ b.primeFactors, l := by
    by_cases hmem : 2 ∈ b.primeFactors
    · rw [Finset.insert_eq_of_mem hmem]; exact dvd_mul_left _ _
    · rw [Finset.prod_insert hmem]
  exact dvd_trans h1 h2

private lemma build_pqp_from_triple {a b c p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {A₀ B₀ C₀ : ℤ} (hsum : A₀ + B₀ = C₀) (hcop : IsCoprime A₀ B₀)
    (hodd : ¬ (2 : ℤ) ∣ A₀) (hB32 : (32 : ℤ) ∣ B₀)
    (hsq : (A₀ * B₀ * C₀) ^ 2 = ((a : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p) ^ 2)
    (hprod : ∀ l : ℕ, l.Prime → ((l : ℤ) ∣ A₀ * B₀ * C₀ ↔ (l : ℤ) ∣ (a : ℤ) * b * c)) :
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p) ^ 2 ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ p ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ b.primeFactors, l) := by
  have h4cases : (4 : ℤ) ∣ A₀ + 1 ∨ (4 : ℤ) ∣ -A₀ + 1 := by
    have hm : A₀ % 2 ≠ 0 := fun h => hodd (Int.dvd_of_emod_eq_zero h)
    have h4 : A₀ % 4 = 1 ∨ A₀ % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · right; exact ⟨-(A₀ / 4), by omega⟩
    · left; exact ⟨A₀ / 4 + 1, by omega⟩
  rcases h4cases with hA4 | hA4
  · refine ⟨freyMinimal A₀ B₀, ?_, ?_, ?_⟩
    · rw [freyMinimal_Δ A₀ B₀ C₀ hsum hA4 (dvd_trans (by norm_num) hB32), hsq]
    · intro l hl
      have hs := freyMinimal_globally_semistable A₀ B₀ C₀ hsum hcop hA4 hB32 hl
      rw [hprod l hl] at hs; exact hs
    · exact serre_conductor_dvd_two_rad_b ha hb hc
        (by rw [freyMinimal_Δ A₀ B₀ C₀ hsum hA4 (dvd_trans (by norm_num) hB32), hsq])
  · have hsum' : (-A₀) + (-B₀) = -C₀ := by linarith
    have hcop' : IsCoprime (-A₀) (-B₀) := hcop.neg_left.neg_right
    have hB32' : (32 : ℤ) ∣ -B₀ := dvd_neg.mpr hB32
    have hsq' : ((-A₀) * (-B₀) * (-C₀)) ^ 2 = ((a : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p) ^ 2 := by
      calc ((-A₀) * (-B₀) * (-C₀)) ^ 2 = (A₀ * B₀ * C₀) ^ 2 := by ring
        _ = _ := hsq
    refine ⟨freyMinimal (-A₀) (-B₀), ?_, ?_, ?_⟩
    · rw [freyMinimal_Δ (-A₀) (-B₀) (-C₀) hsum' hA4 (dvd_trans (by norm_num) hB32'), hsq']
    · intro l hl
      have hs := freyMinimal_globally_semistable (-A₀) (-B₀) (-C₀) hsum' hcop' hA4 hB32' hl
      have heq' : ((l : ℤ) ∣ (-A₀) * (-B₀) * (-C₀)) ↔ ((l : ℤ) ∣ (a : ℤ) * b * c) := by
        rw [show (-A₀) * (-B₀) * (-C₀) = -(A₀ * B₀ * C₀) by ring, dvd_neg, hprod l hl]
      rw [heq'] at hs; exact hs
    · exact serre_conductor_dvd_two_rad_b ha hb hc
        (by rw [freyMinimal_Δ (-A₀) (-B₀) (-C₀) hsum' hA4 (dvd_trans (by norm_num) hB32'), hsq'])

theorem main_proof : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro a b c p q ha hb hc hab hp hq hp5 hq5 h2abc heq
  have hZ : (a : ℤ) ^ p + (b : ℤ) ^ q = (c : ℤ) ^ p := by exact_mod_cast heq
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcopAB : IsCoprime ((a : ℤ) ^ p) ((b : ℤ) ^ q) := (hcopZ.pow_left).pow_right
  have hcopAC : IsCoprime ((a : ℤ) ^ p) (-((c : ℤ) ^ p)) := by
    rcases hcopAB with ⟨u, v, huv⟩
    refine ⟨u - v, -v, ?_⟩
    rw [← hZ]; linear_combination huv
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | haO
  · have hbO : ¬ (2 : ℤ) ∣ (b : ℤ) ^ q := by
      intro h2
      have h2b : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
      have h2g : 2 ∣ (k + k).gcd b := Nat.dvd_gcd ⟨k, by ring⟩ h2b
      rw [hab.gcd_eq_one] at h2g; omega
    have hA32 : (32 : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ p := by
      have h5 : 2 ^ 5 ∣ (k + k) ^ p := dvd_trans (pow_dvd_pow 2 hp5) (pow_dvd_pow_of_dvd ⟨k, by ring⟩ p)
      exact_mod_cast h5
    exact build_pqp_from_triple ha hb hc
      (A₀ := (b : ℤ) ^ q) (B₀ := ((k + k : ℕ) : ℤ) ^ p) (C₀ := (c : ℤ) ^ p)
      (by linarith) hcopAB.symm hbO hA32 (by ring)
      (fun l hl => by
        rw [show (b : ℤ) ^ q * ((k + k : ℕ) : ℤ) ^ p * (c : ℤ) ^ p =
          ((k + k : ℕ) : ℤ) ^ p * (b : ℤ) ^ q * (c : ℤ) ^ p by ring]
        exact prime_dvd_mul_pow_iff hl (by omega) (by omega))
  · rcases Nat.even_or_odd b with ⟨k, rfl⟩ | hbO
    · have haO' : ¬ (2 : ℤ) ∣ (a : ℤ) ^ p := by
        intro h2
        have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
        rcases haO with ⟨m, hm⟩; omega
      have hB32 : (32 : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ q := by
        have h5 : 2 ^ 5 ∣ (k + k) ^ q := dvd_trans (pow_dvd_pow 2 hq5) (pow_dvd_pow_of_dvd ⟨k, by ring⟩ q)
        exact_mod_cast h5
      exact build_pqp_from_triple ha hb hc
        (A₀ := (a : ℤ) ^ p) (B₀ := ((k + k : ℕ) : ℤ) ^ q) (C₀ := (c : ℤ) ^ p)
        hZ hcopAB haO' hB32 (by ring)
        (fun l hl => prime_dvd_mul_pow_iff hl (by omega) (by omega))
    · have haO' : ¬ (2 : ℤ) ∣ (a : ℤ) ^ p := by
        intro h2
        have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
        rcases haO with ⟨m, hm⟩; omega
      have h2c : 2 ∣ c := by
        rcases Nat.prime_two.dvd_mul.mp h2abc with h2ab | h2c'
        · rcases Nat.prime_two.dvd_mul.mp h2ab with h2a | h2b
          · rcases haO with ⟨m, hm⟩; omega
          · rcases hbO with ⟨n, hn⟩; omega
        · exact h2c'
      obtain ⟨k, rfl⟩ := h2c
      have hC32 : (32 : ℤ) ∣ -(((2 * k : ℕ) : ℤ) ^ p) := by
        have h5 : 2 ^ 5 ∣ (2 * k) ^ p := dvd_trans (pow_dvd_pow 2 hp5) (pow_dvd_pow_of_dvd (dvd_mul_right 2 k) p)
        have h5Z : (32 : ℤ) ∣ ((2 * k : ℕ) : ℤ) ^ p := by exact_mod_cast h5
        exact dvd_neg.mpr h5Z
      exact build_pqp_from_triple ha hb hc
        (A₀ := (a : ℤ) ^ p) (B₀ := -(((2 * k : ℕ) : ℤ) ^ p)) (C₀ := -((b : ℤ) ^ q))
        (by linarith) hcopAC haO' hC32 (by ring)
        (fun l hl => by
          rw [show (a : ℤ) ^ p * -(((2 * k : ℕ) : ℤ) ^ p) * -((b : ℤ) ^ q) =
            (a : ℤ) ^ p * (b : ℤ) ^ q * ((2 * k : ℕ) : ℤ) ^ p by ring]
          exact prime_dvd_mul_pow_iff hl (by omega) (by omega))

end BealAG6FreyPQP

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := BealAG6FreyPQP.main_proof
