import OMAReductions.R_oeis_a208249_R1

-- Step oeis-a208249.R1.H1: hypothesis H1 of reduction oeis-a208249.R1 (8 < n <= 3000: a prime p in (n, 2n) with p-1, p+1 practical).
-- Idea: a table of 11 primes p (primality by gcd with 15!, 77!; practicality p-1, p+1 by a subset-sum bitmask `reach` over the divisor list,
-- proved sound below: bit k of reach l set => k is a sum of distinct elements of l), each verified once by `decide +kernel`;
-- every n in 9..3000 is covered by a table entry in (n, 2n), also by `decide +kernel`.

open OMA.S_oeis_a208249

namespace A208249Check

def F15 : ℕ := 1307674368000

set_option maxRecDepth 100000 in
theorem F15_eq : F15 = Nat.factorial 15 := by decide +kernel

theorem hF15 (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 15) : m ∣ F15 := by
  rw [F15_eq]; exact Nat.dvd_factorial h1 h2

def F77 : ℕ := 145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000000

set_option maxRecDepth 100000 in
theorem F77_eq : F77 = Nat.factorial 77 := by decide +kernel

theorem hF77 (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 77) : m ∣ F77 := by
  rw [F77_eq]; exact Nat.dvd_factorial h1 h2

theorem gcd_prime (B F n : ℕ) (hF : ∀ m, 1 ≤ m → m ≤ B → m ∣ F) (h2 : 2 ≤ n) (hlt : n < (B+1)^2) (hg : Nat.gcd n F = 1) : n.Prime := by
  by_contra hnp
  have hqp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hqd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hsq : (Nat.minFac n)^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hle : Nat.minFac n ≤ B := by nlinarith
  have hd : Nat.minFac n ∣ F := hF _ hqp.pos hle
  have h1 : Nat.minFac n ∣ 1 := hg ▸ Nat.dvd_gcd hqd hd
  exact hqp.one_lt.ne' (Nat.dvd_one.mp h1)

def smallP : List ℕ := [2, 3, 5, 7, 11, 13]

theorem smallP_prime : ∀ n ∈ smallP, n.Prime := by decide +kernel

def isP (v : ℕ) : Bool :=
  if v < 16 then smallP.contains v
  else if v < 256 then Nat.gcd v F15 == 1
  else decide (v < 6084) && (Nat.gcd v F77 == 1)

theorem isP_sound (v : ℕ) (h : isP v = true) : v.Prime := by
  unfold isP at h
  by_cases h0 : v < 16
  · rw [if_pos h0] at h
    exact smallP_prime v (List.contains_iff_mem.mp h)
  · rw [if_neg h0] at h
    by_cases h1 : v < 256
    · rw [if_pos h1] at h
      exact gcd_prime 15 F15 v hF15 (by omega) (by norm_num; omega) (beq_iff_eq.mp h)
    · rw [if_neg h1] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact gcd_prime 77 F77 v hF77 (by omega) (by norm_num; omega) (beq_iff_eq.mp h.2)

def divL (m : ℕ) : List ℕ := (List.range (m+1)).filter (fun d => decide (0 < d) && decide (m % d = 0))

theorem mem_divL (m d : ℕ) (hm : 0 < m) : d ∈ divL m ↔ d ∈ Nat.divisors m := by
  unfold divL
  rw [List.mem_filter, List.mem_range, Nat.mem_divisors]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨h1, -⟩
    have := Nat.le_of_dvd hm h1
    exact ⟨by omega, Nat.pos_of_dvd_of_pos h1 hm, Nat.mod_eq_zero_of_dvd h1⟩

theorem divL_nodup (m : ℕ) : (divL m).Nodup :=
  (List.nodup_range).filter _

def reach : List ℕ → ℕ
  | [] => 1
  | d :: l => reach l ||| (reach l <<< d)

theorem reach_sound (l : List ℕ) (hl : l.Nodup) :
    ∀ k, (reach l).testBit k = true → ∃ s : Finset ℕ, (∀ x ∈ s, x ∈ l) ∧ ∑ x ∈ s, x = k := by
  induction l with
  | nil =>
    intro k hk
    simp only [reach] at hk
    have : k = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hk
    exact ⟨∅, by simp, by simp [this]⟩
  | cons d l ih =>
    intro k hk
    have hnd := List.nodup_cons.mp hl
    simp only [reach, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with hk | ⟨hdk, hk⟩
    · obtain ⟨s, hs, hsum⟩ := ih hnd.2 k hk
      exact ⟨s, fun x hx => List.mem_cons_of_mem _ (hs x hx), hsum⟩
    · obtain ⟨s, hs, hsum⟩ := ih hnd.2 (k - d) hk
      have hds : d ∉ s := fun h => hnd.1 (hs d h)
      refine ⟨insert d s, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs x hx)
      · rw [Finset.sum_insert hds, hsum]; omega

def Prac (m : ℕ) : Bool :=
  decide (0 < m) && (reach (divL m) == 2 ^ ((divL m).sum + 1) - 1)

theorem Prac_sound (m : ℕ) (h : Prac m = true) :
    0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k := by
  unfold Prac at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hm, h⟩ := h
  refine ⟨hm, ?_⟩
  have hsum : ∑ d ∈ m.divisors, d = (divL m).sum := by
    have : (divL m).toFinset = m.divisors := by
      ext d; rw [List.mem_toFinset, mem_divL m d hm]
    rw [← this, List.sum_toFinset _ (divL_nodup m)]
    simp
  intro k hk
  rw [hsum] at hk
  have hbit : (reach (divL m)).testBit k = true := by
    rw [h, Nat.testBit_two_pow_sub_one]; simp only [decide_eq_true_eq]; omega
  obtain ⟨s, hs, hsk⟩ := reach_sound _ (divL_nodup m) k hbit
  exact ⟨s, fun x hx => (mem_divL m x hm).mp (hs x hx), hsk⟩

theorem Prac_sound' (m : ℕ) (h : Prac m = true) : IsPractical m := by
  obtain ⟨hm, h2⟩ := Prac_sound m h
  refine ⟨hm, fun k hk => h2 k (le_trans hk ?_)⟩
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m (by omega))

def T : List ℕ := [17, 31, 41, 79, 127, 199, 379, 727, 1409, 2753, 5237]

def tOk (p : ℕ) : Bool := isP p && Prac (p - 1) && Prac (p + 1)

set_option maxRecDepth 100000 in
theorem t_ok : T.all tOk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem t_cover : ∀ n < 3001, 8 < n → T.any (fun p => decide (n < p ∧ p < 2 * n)) = true := by decide +kernel

theorem h1 : OMA.R_oeis_a208249_R1.H1 := by
  unfold OMA.R_oeis_a208249_R1.H1
  intro n h8 hn
  obtain ⟨p, hp, hnp⟩ := List.any_eq_true.mp (t_cover n (by omega) h8)
  simp only [decide_eq_true_eq] at hnp
  have ht := List.all_eq_true.mp t_ok p hp
  simp only [tOk, Bool.and_eq_true] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  exact ⟨p, hnp.1, hnp.2, isP_sound _ h1, Prac_sound' _ h2, Prac_sound' _ h3⟩

end A208249Check

theorem OMA.solution : OMA.R_oeis_a208249_R1.H1 := A208249Check.h1
