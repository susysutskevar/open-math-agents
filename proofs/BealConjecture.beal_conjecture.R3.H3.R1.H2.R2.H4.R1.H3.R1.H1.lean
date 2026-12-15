import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1_H3_R1
import Mathlib

-- Proof of BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H4.R1.H3.R1.H1
-- Unconditional proof of global all-prime semistability (including l = 2) of the minimal
-- Frey-Hellegouarch curve for a^7 + b^7 = c^r (11 <= r prime) and exact Serre-Ribet
-- conductor divisibility serreConductor | 2*rad(a*b).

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



namespace BealAE2Frey77r

open WeierstrassCurve BealGlobalSemistability

private lemma prime_dvd_mul_pow_iff {l : ℕ} (hl : l.Prime) {a b c r : ℕ} (hr : 1 ≤ r) :
    (l : ℤ) ∣ (a : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ r ↔ (l : ℤ) ∣ (a : ℤ) * b * c := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  constructor
  · intro h
    rcases hlZ.dvd_or_dvd h with hab | hcr
    · rcases hlZ.dvd_or_dvd hab with ha7 | hb7
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hlZ.dvd_of_dvd_pow ha7) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hlZ.dvd_of_dvd_pow hb7) _) _
    · exact dvd_mul_of_dvd_right (hlZ.dvd_of_dvd_pow hcr) _
  · intro h
    rcases hlZ.dvd_or_dvd h with hab | hc
    · rcases hlZ.dvd_or_dvd hab with ha | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow ha (by decide)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hb (by decide)) _) _
    · exact dvd_mul_of_dvd_right (dvd_pow hc (by omega)) _

private lemma serre_conductor_dvd_two_rad {a b c r : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {E : WeierstrassCurve ℤ}
    (hD : 256 * E.Δ = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ r) ^ 2) :
    ∏ l ∈ E.Δ.natAbs.primeFactors.filter
      (fun l => ¬ r ∣ padicValNat l E.Δ.natAbs), l ∣
        2 * ∏ l ∈ (a * b).primeFactors, l := by
  have hDnat : 256 * E.Δ.natAbs = (a ^ 7 * b ^ 7 * c ^ r) ^ 2 := by
    have h := congrArg Int.natAbs hD
    rw [Int.natAbs_mul, Int.natAbs_pow] at h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hsub : E.Δ.natAbs.primeFactors.filter
      (fun l => ¬ r ∣ padicValNat l E.Δ.natAbs) ⊆ insert 2 (a * b).primeFactors := by
    intro l hl
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hl
    rcases hl with ⟨⟨hlp, hldvd, hDne⟩, hndvd_r⟩
    by_cases hl2 : l = 2
    · subst hl2; exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      rw [Nat.mem_primeFactors]
      refine ⟨hlp, ?_, by positivity⟩
      by_contra hlab
      haveI : Fact l.Prime := ⟨hlp⟩
      have hl_not256 : ¬ l ∣ 256 := by
        intro h
        have hpow : l ∣ 2 ^ 8 := by simpa using h
        exact hl2 ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow hpow))
      have hl_notab7 : ¬ l ∣ a ^ 7 * b ^ 7 := by
        intro h
        rcases hlp.dvd_mul.mp h with ha7 | hb7
        · exact hlab (dvd_mul_of_dvd_left (hlp.dvd_of_dvd_pow ha7) b)
        · exact hlab (dvd_mul_of_dvd_right (hlp.dvd_of_dvd_pow hb7) a)
      have hval1 : padicValNat l (256 * E.Δ.natAbs) = padicValNat l E.Δ.natAbs := by
        rw [padicValNat.mul (by positivity) hDne, padicValNat.eq_zero_of_not_dvd hl_not256, zero_add]
      have hval2 : padicValNat l ((a ^ 7 * b ^ 7 * c ^ r) ^ 2) = 2 * (r * padicValNat l c) := by
        rw [padicValNat.pow, padicValNat.mul (by positivity) (by positivity),
            padicValNat.eq_zero_of_not_dvd hl_notab7, zero_add, padicValNat.pow]
      have hval : padicValNat l E.Δ.natAbs = r * (2 * padicValNat l c) := by
        rw [← hval1, hDnat, hval2]; ring
      exact hndvd_r (by rw [hval]; exact dvd_mul_right r _)
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun l : ℕ => l) hsub
  have h2 : (∏ l ∈ insert 2 (a * b).primeFactors, l) ∣ 2 * ∏ l ∈ (a * b).primeFactors, l := by
    by_cases hmem : 2 ∈ (a * b).primeFactors
    · rw [Finset.insert_eq_of_mem hmem]; exact dvd_mul_left _ _
    · rw [Finset.prod_insert hmem]
  exact dvd_trans h1 h2

private lemma build_from_triple {a b c r : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr1 : 1 ≤ r)
    {A₀ B₀ C₀ : ℤ} (hsum : A₀ + B₀ = C₀) (hcop : IsCoprime A₀ B₀)
    (hodd : ¬ (2 : ℤ) ∣ A₀) (hB32 : (32 : ℤ) ∣ B₀)
    (hsq : (A₀ * B₀ * C₀) ^ 2 = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ r) ^ 2)
    (hprod : ∀ l : ℕ, l.Prime → ((l : ℤ) ∣ A₀ * B₀ * C₀ ↔ (l : ℤ) ∣ (a : ℤ) * b * c)) :
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ r) ^ 2 ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ (a : ℤ) * b * c → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ (a : ℤ) * b * c →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) ∧
      (∏ l ∈ E.Δ.natAbs.primeFactors.filter
        (fun l => ¬ r ∣ padicValNat l E.Δ.natAbs), l ∣
          2 * ∏ l ∈ (a * b).primeFactors, l) := by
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
    · exact serre_conductor_dvd_two_rad ha hb hc
        (by rw [freyMinimal_Δ A₀ B₀ C₀ hsum hA4 (dvd_trans (by norm_num) hB32), hsq])
  · have hsum' : (-A₀) + (-B₀) = -C₀ := by linarith
    have hcop' : IsCoprime (-A₀) (-B₀) := hcop.neg_left.neg_right
    have hB32' : (32 : ℤ) ∣ -B₀ := dvd_neg.mpr hB32
    have hsq' : ((-A₀) * (-B₀) * (-C₀)) ^ 2 = ((a : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ r) ^ 2 := by
      calc ((-A₀) * (-B₀) * (-C₀)) ^ 2 = (A₀ * B₀ * C₀) ^ 2 := by ring
      _ = _ := hsq
    refine ⟨freyMinimal (-A₀) (-B₀), ?_, ?_, ?_⟩
    · rw [freyMinimal_Δ (-A₀) (-B₀) (-C₀) hsum' hA4 (dvd_trans (by norm_num) hB32'), hsq']
    · intro l hl
      have hs := freyMinimal_globally_semistable (-A₀) (-B₀) (-C₀) hsum' hcop' hA4 hB32' hl
      have heq' : ((l : ℤ) ∣ (-A₀) * (-B₀) * (-C₀)) ↔ ((l : ℤ) ∣ (a : ℤ) * b * c) := by
        rw [show (-A₀) * (-B₀) * (-C₀) = -(A₀ * B₀ * C₀) by ring, dvd_neg, hprod l hl]
      rw [heq'] at hs; exact hs
    · exact serre_conductor_dvd_two_rad ha hb hc
        (by rw [freyMinimal_Δ (-A₀) (-B₀) (-C₀) hsum' hA4 (dvd_trans (by norm_num) hB32'), hsq'])

theorem main_proof : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1_H3_R1.H1 := by
  intro a b c r ha hb hc hab hrP hrO hr11 heq
  have hZ : (a : ℤ) ^ 7 + (b : ℤ) ^ 7 = (c : ℤ) ^ r := by exact_mod_cast heq
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcopAB : IsCoprime ((a : ℤ) ^ 7) ((b : ℤ) ^ 7) := hcopZ.pow
  have hcopAC : IsCoprime ((a : ℤ) ^ 7) (-((c : ℤ) ^ r)) := by
    rcases hcopAB with ⟨u, v, huv⟩
    refine ⟨u - v, -v, ?_⟩
    rw [← hZ]; linear_combination huv
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | haO
  · -- a = 2k even => b odd, 32 | a^7
    have hbO : ¬ (2 : ℤ) ∣ (b : ℤ) ^ 7 := by
      intro h2
      have h2b : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
      have h2a : 2 ∣ k + k := ⟨k, by ring⟩
      have h2g : 2 ∣ (k + k).gcd b := Nat.dvd_gcd h2a h2b
      rw [hab.gcd_eq_one] at h2g; omega
    have hA32 : (32 : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ 7 := by
      have : ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
      rw [this, mul_pow]; exact ⟨4 * (k : ℤ) ^ 7, by ring⟩
    exact build_from_triple ha hb hc (by omega)
      (A₀ := (b : ℤ) ^ 7) (B₀ := ((k + k : ℕ) : ℤ) ^ 7) (C₀ := (c : ℤ) ^ r)
      (by linarith) hcopAB.symm hbO hA32 (by ring)
      (fun l hl => by
        rw [show (b : ℤ) ^ 7 * ((k + k : ℕ) : ℤ) ^ 7 * (c : ℤ) ^ r =
          ((k + k : ℕ) : ℤ) ^ 7 * (b : ℤ) ^ 7 * (c : ℤ) ^ r by ring]
        exact prime_dvd_mul_pow_iff hl (by omega))
  · rcases Nat.even_or_odd b with ⟨k, rfl⟩ | hbO
    · -- b = 2k even => a odd, 32 | b^7
      have haO' : ¬ (2 : ℤ) ∣ (a : ℤ) ^ 7 := by
        intro h2
        have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
        rcases haO with ⟨m, hm⟩; omega
      have hB32 : (32 : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ 7 := by
        have : ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
        rw [this, mul_pow]; exact ⟨4 * (k : ℤ) ^ 7, by ring⟩
      exact build_from_triple ha hb hc (by omega)
        (A₀ := (a : ℤ) ^ 7) (B₀ := ((k + k : ℕ) : ℤ) ^ 7) (C₀ := (c : ℤ) ^ r)
        hZ hcopAB haO' hB32 (by ring)
        (fun l hl => prime_dvd_mul_pow_iff hl (by omega))
    · -- a odd, b odd => c even, 32 | c^r
      have haO' : ¬ (2 : ℤ) ∣ (a : ℤ) ^ 7 := by
        intro h2
        have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast h2)
        rcases haO with ⟨m, hm⟩; omega
      have h2c : 2 ∣ c := by
        have h2cr : 2 ∣ c ^ r := by
          rw [← heq]
          rcases haO with ⟨m, rfl⟩
          rcases hbO with ⟨n, rfl⟩
          have ha7 : (2 * m + 1) ^ 7 % 2 = 1 := by
            rw [Nat.pow_mod]; norm_num
          have hb7 : (2 * n + 1) ^ 7 % 2 = 1 := by
            rw [Nat.pow_mod]; norm_num
          omega
        exact Nat.prime_two.dvd_of_dvd_pow h2cr
      obtain ⟨k, rfl⟩ := h2c
      have hC32 : (32 : ℤ) ∣ -(((2 * k : ℕ) : ℤ) ^ r) := by
        have h5 : 2 ^ 5 ∣ (2 * k) ^ r := dvd_trans (pow_dvd_pow 2 (by omega : 5 ≤ r))
          (pow_dvd_pow_of_dvd (dvd_mul_right 2 k) r)
        have h5Z : (32 : ℤ) ∣ ((2 * k : ℕ) : ℤ) ^ r := by exact_mod_cast h5
        exact dvd_neg.mpr h5Z
      exact build_from_triple ha hb hc (by omega)
        (A₀ := (a : ℤ) ^ 7) (B₀ := -(((2 * k : ℕ) : ℤ) ^ r)) (C₀ := -((b : ℤ) ^ 7))
        (by linarith) hcopAC haO' hC32 (by ring)
        (fun l hl => by
          rw [show (a : ℤ) ^ 7 * -(((2 * k : ℕ) : ℤ) ^ r) * -((b : ℤ) ^ 7) =
            (a : ℤ) ^ 7 * (b : ℤ) ^ 7 * ((2 * k : ℕ) : ℤ) ^ r by ring]
          exact prime_dvd_mul_pow_iff hl (by omega))

end BealAE2Frey77r

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1_H3_R1.H1 := BealAE2Frey77r.main_proof
