import OMAReductions.R_oeis_a211384_R1
import Mathlib

/-!
# Step `oeis-a211384.R1.H2`: split by a shared prime between divisor terms

Context: OEIS A211384, `a(1) = 1`, `a(2) = 3`, and for `n > 2`, `a(n)` is the least number
`> a(n-1)` divisible by `a(d)` for every divisor `d` of `n`. The step asks `a n ≠ a (n - 1) + 1`
for even `n ≥ 26` with `n - 1` composite.

By construction `a d ∣ a n` for every proper divisor `d` of `n`. If a proper divisor `d` of `n` and
a proper divisor `e` of `n - 1` have `gcd (a d) (a e) > 1`, that common factor divides both `a n`
and `a (n - 1)`, so they are not consecutive.

* `H1`: such `d`, `e` exist. Proved in the leaf; numerically it covers 1076 of the 1446 indices
  of the step below 4000, and 32838 of 40404 up to `10^5`.
* `H2`: every such gcd is `1`. This is the open remainder; it is not a finite patch
  (`n = 26, 34, 36, 46, 50, …`; 7566 indices up to `10^5`, growing linearly).

`main` is a case split on the existence of `d`, `e`.
-/
-- Credit: @givanse

namespace OMA.R_oeis_a211384_R1_H2_R1

open OMA.S_oeis_a211384

/-- Proper divisors of `n` and of `n - 1` whose terms share a prime factor. -/
def H1 : Prop :=
  ∀ n : ℕ, 26 ≤ n → 2 ∣ n → ¬ (n - 1).Prime →
    (∃ d e : ℕ, 0 < d ∧ d < n ∧ d ∣ n ∧ 0 < e ∧ e < n - 1 ∧ e ∣ n - 1 ∧
      1 < Nat.gcd (a d) (a e)) →
    a n ≠ a (n - 1) + 1

/-- Remainder: all such terms are coprime. -/
def H2 : Prop :=
  ∀ n : ℕ, 26 ≤ n → 2 ∣ n → ¬ (n - 1).Prime →
    ¬ (∃ d e : ℕ, 0 < d ∧ d < n ∧ d ∣ n ∧ 0 < e ∧ e < n - 1 ∧ e ∣ n - 1 ∧
      1 < Nat.gcd (a d) (a e)) →
    a n ≠ a (n - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a211384_R1.H2 := by
  intro h1 h2 n hn he hp
  by_cases h : ∃ d e : ℕ, 0 < d ∧ d < n ∧ d ∣ n ∧ 0 < e ∧ e < n - 1 ∧ e ∣ n - 1 ∧
      1 < Nat.gcd (a d) (a e)
  · exact h1 n hn he hp h
  · exact h2 n hn he hp h

end OMA.R_oeis_a211384_R1_H2_R1

