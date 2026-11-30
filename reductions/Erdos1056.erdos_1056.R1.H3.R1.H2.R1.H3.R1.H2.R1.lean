import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1

/-!
Reduction of the step `Erdos1056.erdos_1056.R1.H3.R1.H2.R1.H3.R1.H2` (`k ≥ 16`) into
`H1` (the case `k = 16`) and `H2` (the remaining open range `k ≥ 17`).

As in the parent reductions, `k` consecutive intervals with products `≡ 1 (mod p)` are the same
as `k + 1` boundaries `b = m + 1` whose factorials `m! mod p` coincide. The case `k = 16` has an
explicit finite witness: at `p = 156821579` the seventeen values

  `m = 0, 1, 15378389, 38971440, 46953661, 55240265, 63400569, 65444745, 91376833, 93421009,
  101581313, 109500674, 109867917, 122643784, 141443189, 155774636, 156821577`

all have `m! ≡ 1 (mod p)` (this formulation counts `0! = 1! = 1`). OEIS A060427 lists
`a(16) = 169916011` (Paul J. Lee, 2026), where seventeen values `m!` equal `140320727`; that
prime is a second witness. The step proof checks the factorials in the kernel, using Wilson's
theorem `m! * (p - 1 - m)! ≡ (-1)^(m + 1) (mod p)` so that only `m! ` for `m ≤ 65444745` has
to be computed. The range `k ≥ 17` remains open.
-/

namespace OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1

open Erdos1056

/-- The case `k = 16`, witnessed at `p = 156821579`. -/
def H1 : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (b : Fin (16 + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

/-- The remaining open range `k ≥ 17`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

theorem main : H1 → H2 → OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 17 with h | h
  · obtain rfl : k = 16 := by omega
    exact h1
  · exact h2 k h

end OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1
