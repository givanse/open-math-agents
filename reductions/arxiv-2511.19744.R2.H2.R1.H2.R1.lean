import OMAReductions.R_arxiv_2511_19744_R2_H2_R1

-- Credit: @givanse

/-!
# Toda primes, 5-avoiding case: the third generation over `N₀`

Target: step `arxiv-2511.19744.R2.H2.R1.H2`: an odd squarefree self-generated `n` (every prime
`r ∣ n` has `r - 1 ∣ 4n`) with `5 ∤ n` and `N₀ ∣ n`, where
`N₀ = 3 · 7 · 13 · 29 · 43 · 53 · 79 · 157 · 547 · 1093`, has a Toda prime other than `5`.

Over `N₀` the next primes of the `5`-avoiding closure of `{3}` are available at once:
`59 - 1 = 2 · 29`, `107 - 1 = 2 · 53`, `173 - 1 = 4 · 43`, `317 - 1 = 4 · 79` and
`4373 - 1 = 4 · 1093` all divide `4 N₀`, hence `4n`. All five are odd primes different from `5`,
so any of them that does not divide `n` is a Toda prime of `n` (an odd prime `q` with
`q - 1 ∣ 4n` and `q ∤ n` is coprime to `4n / (q - 1)`). So:

* `H1`: `N₀ ∣ n` and `59 · 107 · 173 · 317 · 4373 ∤ n` (some next-generation prime is missing);
* `H2`: `N₀ · 59 · 107 · 173 · 317 · 4373 ∣ n`, the remaining core.
-/

namespace OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R1

open OMA.S_arxiv_2511_19744

/-- The case `N₀ ∣ n` and `59 · 107 · 173 · 317 · 4373 ∤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 3 ∣ n → ¬ 5 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n) →
    (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) ∣ n →
    ¬ (59 * 107 * 173 * 317 * 4373) ∣ n →
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p

/-- The case `N₀ ∣ n` and `59 · 107 · 173 · 317 · 4373 ∣ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 3 ∣ n → ¬ 5 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n) →
    (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) ∣ n →
    (59 * 107 * 173 * 317 * 4373) ∣ n →
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H2_R1.H2 := by
  intro h1 h2 n hsq hodd h3 h5 hself hN
  by_cases h : (59 * 107 * 173 * 317 * 4373) ∣ n
  · exact h2 n hsq hodd h3 h5 hself hN h
  · exact h1 n hsq hodd h3 h5 hself hN h

end OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R1
