import OMAReductions.R_oeis_a334194_R1
import Mathlib

-- Step oeis-a334194.R1.H1: hypothesis H1 of reduction oeis-a334194.R1 (finite range n ≤ 250)
-- Credit: @givanse

/-!
Method. `P` lists the 54 primes below 252 and `C` the 53 pairs of consecutive entries. Three
`decide +kernel` checks: every `m < 252` outside `P` is below 2 or has a proper divisor (so `P` is
complete); two listed primes `p < q` either have a listed prime strictly between them or form a pair
of `C`; and the bound `(n - p) * (q - n) < n` holds for every `n ≤ 250` (other than 0..2, 7, 23)
strictly inside a pair of `C`. For the real statement, `q ≤ 251` because 251 is prime and `n ≤ 250`.
-/

namespace OMA.R_oeis_a334194_R1_H1_proof

/-- The primes below 252. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

/-- Consecutive pairs of listed primes. -/
def C : List (ℕ × ℕ) := P.zip P.tail

theorem comp_check : ∀ p ∈ P, ∀ q ∈ P, p < q → (∃ m ∈ P, p < m ∧ m < q) ∨ (p, q) ∈ C := by
  decide +kernel

theorem fin_check : ∀ n ∈ List.range 251, 3 ≤ n → n ≠ 7 → n ≠ 23 → ∀ pq ∈ C, pq.1 < n → n < pq.2 →
    (n - pq.1) * (pq.2 - n) < n := by
  decide +kernel

theorem prime_check : ∀ x ∈ C, ∀ y ∈ C, x.2 = y.1 → 3 ≤ x.2 → x.2 ≠ 7 → x.2 ≠ 23 → x.2 ≤ 250 →
    (x.2 - x.1) * (y.2 - x.2) < x.2 := by
  decide +kernel

theorem complete_check :
    ∀ m ∈ List.range 252, m ∈ P ∨ m < 2 ∨ ∃ d ∈ List.range m, 2 ≤ d ∧ m % d = 0 := by
  decide +kernel

theorem mem_P {m : ℕ} (hm : m.Prime) (h : m < 252) : m ∈ P := by
  rcases complete_check m (List.mem_range.2 h) with h1 | h1 | ⟨d, hd, h2, h3⟩
  · exact h1
  · exact absurd hm.two_le (by omega)
  · have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
    have hdlt : d < m := List.mem_range.1 hd
    rcases hm.eq_one_or_self_of_dvd d hdm with h4 | h4 <;> omega

theorem mem_P_prime : ∀ m ∈ P, m.Prime := by
  simp only [P, List.forall_mem_cons, List.forall_mem_nil]
  norm_num

end OMA.R_oeis_a334194_R1_H1_proof

theorem OMA.solution : OMA.R_oeis_a334194_R1.H1 := by
  intro n hn h3 h7 h23 p q hp hq hpn hnq hpm hqm
  have h251 : Nat.Prime 251 := by norm_num
  have hq251 : q ≤ 251 := by
    by_contra hc
    exact hqm 251 (by omega) (by omega) h251
  have hpP := OMA.R_oeis_a334194_R1_H1_proof.mem_P hp (by omega)
  have hqP := OMA.R_oeis_a334194_R1_H1_proof.mem_P hq (by omega)
  by_cases hnp : n.Prime
  · have hnP := OMA.R_oeis_a334194_R1_H1_proof.mem_P hnp (by omega)
    rcases OMA.R_oeis_a334194_R1_H1_proof.comp_check p hpP n hnP hpn with ⟨m, hm, h1, h2⟩ | hC1
    · exact absurd (OMA.R_oeis_a334194_R1_H1_proof.mem_P_prime m hm) (hpm m h1 h2)
    · rcases OMA.R_oeis_a334194_R1_H1_proof.comp_check n hnP q hqP hnq with ⟨m, hm, h1, h2⟩ | hC2
      · exact absurd (OMA.R_oeis_a334194_R1_H1_proof.mem_P_prime m hm) (hqm m h1 h2)
      · exact OMA.R_oeis_a334194_R1_H1_proof.prime_check (p, n) hC1 (n, q) hC2 rfl h3 h7 h23 hn
  · rcases OMA.R_oeis_a334194_R1_H1_proof.comp_check p hpP q hqP (by omega) with ⟨m, hm, h1, h2⟩ | hC
    · have hmp := OMA.R_oeis_a334194_R1_H1_proof.mem_P_prime m hm
      rcases Nat.lt_trichotomy m n with h | h | h
      · exact absurd hmp (hpm m h1 h)
      · exact absurd (h ▸ hmp) hnp
      · exact absurd hmp (hqm m h h2)
    · exact OMA.R_oeis_a334194_R1_H1_proof.fin_check n (List.mem_range.2 (by omega)) h3 h7 h23
        (p, q) hC hpn hnq
