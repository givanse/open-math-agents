import OMAReductions.R_mse_2615963_R2

-- Reduction mse-2615963.R2.H1.R1 of step mse-2615963.R2.H1
-- Credit: @givanse

/-! # Step mse-2615963.R2.H1.R1: split by the number of distinct prime factors

The hypothesis of `OMA.R_mse_2615963_R2.H1` (by @physbuzz) says that every prime `p ∣ n`
has `n/p ≡ 1 (mod p(p-1))`, so a composite such `n` is squarefree, Carmichael and Giuga.
H1 is the slice where `n` has at most three distinct prime factors. There the largest prime
`r ∣ n` forces `n/r ≥ r^2 - r + 1`, while `n/r` is a product of at most two smaller
distinct primes, so `n/r ≤ (r-1)(r-2)`; hence no such `n` exists and H1 holds vacuously.
H2 is the remaining case of at least four distinct prime factors. It is open: a composite `n`
in it would be a counterexample to the Agoh–Giuga conjecture.
-/

namespace OMA.R_mse_2615963_R2_H1_R1

/-- The slice with at most three distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, 1<n → Odd n → ¬n.Prime → n.primeFactors.card ≤ 3 →
    (∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

/-- The open remainder: at least four distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, 1<n → Odd n → ¬n.Prime → 3 < n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

theorem main : H1 → H2 → OMA.R_mse_2615963_R2.H1 := by
  intro h1 h2 n hn odd nc hyp
  by_cases hc : n.primeFactors.card ≤ 3
  · exact h1 n hn odd nc hc hyp
  · exact h2 n hn odd nc (by omega) hyp

end OMA.R_mse_2615963_R2_H1_R1
