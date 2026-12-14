import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Signed `(5, 3, p)` CM Branch (`Y^4 % 25 in {11, 21}`): Semistable Frey-Hellegouarch Curve

Reduction BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H3.R1.H1.R1 of step
BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H3.R1.H1.

For any primitive signed solution `X^5 + Y^3 = Z^p` (`p > 109` prime, `5 ∣ X`, `¬ 5 ∣ Y`, `¬ 5 ∣ Z`),
constructs unconditionally in `H1` the semistable Frey-Hellegouarch elliptic curve
`E : Y_c² = X_c³ - 3 Y² X_c + 2 (Zᵖ + X⁵)` over `WeierstrassCurve ℤ` with:
* `E.c₄ = 144 * Y ^ 2`, `E.Δ = -6912 * X ^ 5 * Z ^ p ≠ 0`,
* semistability `¬ (l : ℤ) ∣ E.c₄` at every prime `l ≥ 5` dividing `E.Δ`,
* Ribet valuation divisibility `p ∣ E.Δ.natAbs.factorization l` at every prime `l ≥ 5` with `(l : ℤ) ∣ Z`,
* and `5 ∣ E.Δ.natAbs.factorization l` at every prime `l ≥ 5` with `(l : ℤ) ∣ X`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-- Unconditional semistable Frey-Hellegouarch elliptic curve for primitive `X^5 + Y^3 = Z^p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) (X Y Z : ℤ), p.Prime → 109 < p → X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    X.natAbs.Coprime Y.natAbs → X.natAbs.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    X ^ 5 + Y ^ 3 = Z ^ p → (5 : ℤ) ∣ X → ¬ (5 : ℤ) ∣ Y → ¬ (5 : ℤ) ∣ Z →
    ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Y ^ 2 ∧
      E.Δ = -6912 * X ^ 5 * Z ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ Z → p ∣ E.Δ.natAbs.factorization l) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ X → 5 ∣ E.Δ.natAbs.factorization l)

/-- Open CM divisibility core (`6 ∣ X`) armed with the semistable `(5, 3, p)` Frey curve. -/
def H2 : Prop :=
  ∀ (p : ℕ) (X Y Z : ℤ), p.Prime → 109 < p → X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    X.natAbs.Coprime Y.natAbs → X.natAbs.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    X ^ 5 + Y ^ 3 = Z ^ p → (5 : ℤ) ∣ X → ¬ (5 : ℤ) ∣ Y → ¬ (5 : ℤ) ∣ Z →
    (Y ^ 4 % 25 = 11 ∨ Y ^ 4 % 25 = 21) →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Y ^ 2 ∧
      E.Δ = -6912 * X ^ 5 * Z ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ Z → p ∣ E.Δ.natAbs.factorization l) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ X → 5 ∣ E.Δ.natAbs.factorization l)) →
    (6 : ℤ) ∣ X

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 p X Y Z hsc hY25
  rcases hsc with ⟨hp, h109, hX0, hY0, hZ0, ⟨hXY, hXZ, hYZ⟩, heq, h5X, h5Y, h5Z⟩
  have hE := h1 p X Y Z hp h109 hX0 hY0 hZ0 hXY hXZ hYZ heq h5X h5Y h5Z
  exact h2 p X Y Z hp h109 hX0 hY0 hZ0 hXY hXZ hYZ heq h5X h5Y h5Z hY25 hE

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R1_H1_R1
