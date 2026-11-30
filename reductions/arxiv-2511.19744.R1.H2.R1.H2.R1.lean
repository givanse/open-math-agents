import OMAReductions.R_arxiv_2511_19744_R1_H2_R1
import Mathlib

-- Credit: @givanse

/-!
# Toda primes of multiples of 273: the second-generation candidates

Target: step `arxiv-2511.19744.R1.H2.R1.H2`: if `273 ∣ n` and at most one of the eight
first-generation candidates `5, 29, 43, 53, 79, 157, 547, 1093` fails to divide `n`, then `n`
has two distinct Toda primes.

Here `n` is a multiple of at least seven of the eight candidates, so many more primes `q` have
`q - 1 ∣ 4n`: the second generation, e.g. `11 - 1 = 2 · 5`, `31 - 1 = 2 · 3 · 5`,
`59 - 1 = 2 · 29`, `107 - 1 = 2 · 53`, `173 - 1 = 4 · 43`, `317 - 1 = 4 · 79`,
`4373 - 1 = 4 · 1093`. We add every prime `q < 5000` with
`q - 1 ∣ 4 · 3 · 7 · 13 · 5 · 29 · 43 · 53 · 79 · 157 · 547 · 1093` (31 primes) to the eight
candidates, giving 39 odd primes. Each divides neither `4` nor `q - 1`, so it is a Toda prime of
`n` exactly when `q - 1 ∣ 4n` and `q ∤ n`. Which of them qualify depends on which first-generation
candidate (if any) is missing, so the split counts the qualifying ones directly:

* `H1`: at least two of the 39 primes `q` have `q - 1 ∣ 4n` and `q ∤ n` (then those two are Toda
  primes);
* `H2`: at most one does: `n` is also a multiple of all (or all but one) of the available
  second-generation primes below 5000, and Toda primes must come from the third generation.
-/

namespace OMA.R_arxiv_2511_19744_R1_H2_R1_H2_R1

open OMA.S_arxiv_2511_19744

/-- At least two of the 39 first- and second-generation candidates are Toda primes of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 273 ∣ n →
    (({5, 29, 43, 53, 79, 157, 547, 1093} : Finset ℕ).filter (fun p => ¬ p ∣ n)).card ≤ 1 →
    2 ≤ (({5, 11, 29, 31, 43, 53, 59, 61, 71, 79, 107, 131, 157, 173, 211, 317, 349, 421, 431, 547, 743, 911, 1061, 1093, 1291, 1571, 1741, 2213, 2237, 2371, 2437, 2731, 3011, 3181, 3319, 3613, 4373, 4397, 4583} : Finset ℕ).filter (fun p => (p - 1) ∣ 4 * n ∧ ¬ p ∣ n)).card →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

/-- At most one of the 39 first- and second-generation candidates is a Toda prime of `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 273 ∣ n →
    (({5, 29, 43, 53, 79, 157, 547, 1093} : Finset ℕ).filter (fun p => ¬ p ∣ n)).card ≤ 1 →
    (({5, 11, 29, 31, 43, 53, 59, 61, 71, 79, 107, 131, 157, 173, 211, 317, 349, 421, 431, 547, 743, 911, 1061, 1093, 1291, 1571, 1741, 2213, 2237, 2371, 2437, 2731, 3011, 3181, 3319, 3613, 4373, 4397, 4583} : Finset ℕ).filter (fun p => (p - 1) ∣ 4 * n ∧ ¬ p ∣ n)).card ≤ 1 →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H2_R1.H2 := by
  intro h1 h2 n hn h273 hC
  rcases le_or_gt 2 (({5, 11, 29, 31, 43, 53, 59, 61, 71, 79, 107, 131, 157, 173, 211, 317, 349, 421, 431, 547, 743, 911, 1061, 1093, 1291, 1571, 1741, 2213, 2237, 2371, 2437, 2731, 3011, 3181, 3319, 3613, 4373, 4397, 4583} : Finset ℕ).filter (fun p => (p - 1) ∣ 4 * n ∧ ¬ p ∣ n)).card with h | h
  · exact h1 n hn h273 hC h
  · exact h2 n hn h273 hC (by omega)

end OMA.R_arxiv_2511_19744_R1_H2_R1_H2_R1


