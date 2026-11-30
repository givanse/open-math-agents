import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Step Erdos1056.erdos_1056.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1: Erdős 1056 for k = 16

At `p = 156821579` the seventeen values
`m = 0, 1, 15378389, 38971440, 46953661, 55240265, 63400569, 65444745, 91376833, 93421009, 101581313, 109500674, 109867917, 122643784, 141443189, 155774636, 156821577`
all have `m! ≡ 1 (mod p)` (this formulation counts `0! = 1! = 1`; OEIS A060427 counts from `1!`).
So the sixteen consecutive intervals between the boundaries `b = m + 1` have products `≡ 1 (mod p)`.

Wilson's theorem gives `m! * (p - 1 - m)! = (-1) ^ (p - 1 - m + 1)` in `ZMod p` (`reflect`), so a value
`m > (p - 1) / 2` follows from `(p - 1 - m)! = ±1`. Only the factorials `x!` for
`x ≤ 65444745` have to be computed: one ascending chain of kernel-checked segments
from `1` with checkpoints at `x = 1046942, 15378389, 34177794, 38971440, 46953661, 47320904, 55240265, 63400569, 65444745`.

Each segment is a `decide +kernel` evaluation of `pr`, which multiplies 64 consecutive factors per
step as 32 pair products `(a + j) * (a + 65 - j) = a * (a + 65) + j * (65 - j)` (one addition and one
multiplication per two factors), reduced modulo `p`; `lin` takes the last few factors before a
checkpoint, and `glue` joins segments with `Finset.prod_Ico_consecutive`. Each segment is a `def` with a
`Subtype` value rather than a `theorem`: theorems are elaborated concurrently, so all kernel evaluations
would run at once (more than 4 GB of memory); definitions are checked one after another (about 1.4 GB).
-/

namespace OMA.E1056K16

open Finset Nat

/-- `acc * ∏ (q + c_j) % p` for the 32 constants `c_j = j * (65 - j)`. With `q = a * (a + 65)` the
factors are the pair products `(a + j) * (a + 65 - j)`, so this is `acc * (a + 1) ⋯ (a + 64) % p`
computed with 32 additions and 32 multiplications. -/
def blk (p q acc : ℕ) : ℕ := acc * (q + 64) * (q + 126) * (q + 186) * (q + 244) * (q + 300) * (q + 354) * (q + 406) * (q + 456) * (q + 504) * (q + 550) * (q + 594) * (q + 636) * (q + 676) * (q + 714) * (q + 750) * (q + 784) * (q + 816) * (q + 846) * (q + 874) * (q + 900) * (q + 924) * (q + 946) * (q + 966) * (q + 984) * (q + 1000) * (q + 1014) * (q + 1026) * (q + 1036) * (q + 1044) * (q + 1050) * (q + 1054) * (q + 1056) % p

/-- `acc * a * (a + 1) * ⋯ * (a + 64 n - 1)` modulo `p`, sixty-four factors per step. The patterns
on `a` and `acc` make the kernel evaluate both arguments at every step. -/
def pr (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, 0, _ => pr p n 64 0
  | n + 1, a + 1, 0 => pr p n (a + 65) 0
  | n + 1, a + 1, acc + 1 => pr p n (a + 65) (blk p (a * (a + 65)) (acc + 1))

/-- `acc * a * (a + 1) * ⋯ * (a + n - 1)` modulo `p`, one factor per step. -/
def lin (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, 0, _ => lin p n 1 0
  | n + 1, a + 1, 0 => lin p n (a + 2) 0
  | n + 1, a + 1, acc + 1 => lin p n (a + 2) ((acc + 1) * (a + 1) % p)

theorem blk_eq (p a acc : ℕ) :
    blk p (a * (a + 65)) acc = acc * (∏ i ∈ Ico (a + 1) (a + 65), i) % p := by
  rw [blk, prod_Ico_eq_prod_range, show a + 65 - (a + 1) = 64 by omega]
  simp only [prod_range_succ, prod_range_zero]
  ring_nf

theorem pr_succ (p n a acc : ℕ) :
    pr p (n + 1) a acc = pr p n (a + 64) ((acc * ∏ i ∈ Ico a (a + 64), i) % p) := by
  rcases a with _ | a
  · have h : (∏ i ∈ Ico 0 (0 + 64), i) = 0 := prod_eq_zero (i := 0) (by simp) rfl
    rw [h, mul_zero, Nat.zero_mod]
    simp only [pr]
  · rcases acc with _ | acc
    · simp [pr]
    · simp only [pr]
      rw [blk_eq, show a + 1 + 64 = a + 65 by omega]

theorem lin_succ (p n a acc : ℕ) : lin p (n + 1) a acc = lin p n (a + 1) (acc * a % p) := by
  rcases a with _ | a
  · simp [lin]
  · rcases acc with _ | acc
    · simp [lin]
    · simp [lin]

theorem pr_modEq (p : ℕ) :
    ∀ n a acc, pr p n a acc ≡ acc * ∏ i ∈ Ico a (a + 64 * n), i [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro a acc
    exact congrArg (· % p) (by simp [pr] : pr p 0 a acc = acc * ∏ i ∈ Ico a (a + 64 * 0), i)
  | succ n ih =>
    intro a acc
    rw [pr_succ]
    refine (ih (a + 64) _).trans ?_
    rw [← prod_Ico_consecutive _ (show a ≤ a + 64 by omega)
      (show a + 64 ≤ a + 64 * (n + 1) by omega), show a + 64 + 64 * n = a + 64 * (n + 1) by ring,
      ← mul_assoc]
    exact (Nat.mod_modEq _ _).mul_right _

theorem lin_modEq (p : ℕ) : ∀ n a acc, lin p n a acc ≡ acc * ∏ i ∈ Ico a (a + n), i [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro a acc
    exact congrArg (· % p) (by simp [lin] : lin p 0 a acc = acc * ∏ i ∈ Ico a (a + 0), i)
  | succ n ih =>
    intro a acc
    rw [lin_succ]
    refine (ih (a + 1) (acc * a % p)).trans ?_
    rw [prod_eq_prod_Ico_succ_bot (by omega : a < a + (n + 1)),
      show a + 1 + n = a + (n + 1) by omega, ← mul_assoc]
    exact (Nat.mod_modEq _ _).mul_right _

/-- A checked segment `[t, t + 64 n)`: `v' ≡ v * ∏ [t, t')`. -/
theorem segP (p n t t' v v' : ℕ) (h : t' = t + 64 * n) (hc : pr p n t v = v') :
    v' ≡ v * ∏ i ∈ Ico t t', i [MOD p] := by
  subst h
  rw [← hc]
  exact pr_modEq p n t v

/-- A checked segment `[t, t')` of single steps. -/
theorem segL (p t t' v v' : ℕ) (h : t ≤ t') (hc : lin p (t' - t) t v = v') :
    v' ≡ v * ∏ i ∈ Ico t t', i [MOD p] := by
  have := lin_modEq p (t' - t) t v
  rw [hc, show t + (t' - t) = t' by omega] at this
  exact this

/-- Gluing a segment onto a factorial: `v ≡ (t - 1)!` and `v' ≡ v * ∏ [t, t')` give `v' ≡ (t' - 1)!`
(stated with `∏ [1, t)`). -/
theorem glue {p t t' v v' : ℕ} (h2 : v' ≡ v * ∏ i ∈ Ico t t', i [MOD p])
    (h1 : v ≡ ∏ i ∈ Ico 1 t, i [MOD p]) (ht : 1 ≤ t) (ht' : t ≤ t') :
    v' ≡ ∏ i ∈ Ico 1 t', i [MOD p] := by
  rw [← prod_Ico_consecutive _ ht ht']
  exact h2.trans (h1.mul_right _)

theorem fact_of {p x v : ℕ} (h : v ≡ ∏ i ∈ Ico 1 (x + 1), i [MOD p]) : (x ! : ZMod p) = v := by
  rw [← prod_Ico_id_eq_factorial]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 h).symm

/-- Wilson reflection: `m! * (p - 1 - m)! = (-1) ^ (p - 1 - m + 1)` in `ZMod p`. -/
theorem reflect {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m < p) :
    (m ! : ZMod p) * ((p - 1 - m)! : ZMod p) = (-1) ^ (p - 1 - m + 1) := by
  have := Fact.mk hp
  have h1 := Nat.factorial_mul_descFactorial (show p - 1 - m ≤ p - 1 by omega)
  rw [show p - 1 - (p - 1 - m) = m by omega] at h1
  have h3 := ZMod.wilsons_lemma (p := p)
  rw [← h1, Nat.cast_mul, ZMod.cast_descFactorial (show p - 1 - m ≤ p by omega)] at h3
  have h4 : ((-1 : ZMod p) ^ (p - 1 - m)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : ZMod p) ^ (p - 1 - m) * h3 - ((m ! : ZMod p) * ((p - 1 - m)! : ZMod p)) * h4

/-- A reflected value: from `(p - 1 - m)! = s` with `s = (-1) ^ (p - 1 - m + 1)`, `m! = 1`. -/
theorem one_of_reflect {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m < p) {s : ZMod p}
    (hv : ((p - 1 - m)! : ZMod p) = s) (hs : s = (-1) ^ (p - 1 - m + 1)) : (m ! : ZMod p) = 1 := by
  have h := reflect hp hm
  rw [hv] at h
  have h2 : s ^ 2 = 1 := by rw [hs, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [← hs] at h
  linear_combination s * h + (1 - (m ! : ZMod p)) * h2

theorem neg_one_of_modEq {p v : ℕ} (hp : 1 ≤ p) {x : ℕ} (h : (x ! : ZMod p) = v) (hv : v = p - 1) :
    (x ! : ZMod p) = -1 := by
  rw [h, hv, Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- An interval between two values with `m! = 1` has product `≡ 1`. -/
theorem interval_one {p u v : ℕ} (huv : u ≤ v) (hu : (u ! : ZMod p) = 1) (hv : (v ! : ZMod p) = 1) :
    (∏ n ∈ Ico (u + 1) (v + 1), n) ≡ 1 [MOD p] := by
  have h := prod_Ico_consecutive (fun i : ℕ => i) (show 1 ≤ u + 1 by omega) (show u + 1 ≤ v + 1 by omega)
  rw [prod_Ico_id_eq_factorial, prod_Ico_id_eq_factorial] at h
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  have h' := congrArg (fun n : ℕ => (n : ZMod p)) h
  simp only [Nat.cast_mul, hu, hv, one_mul] at h'
  exact h'

end OMA.E1056K16

namespace OMA.E1056K16

open Finset Nat

theorem prime_P : Nat.Prime 156821579 := by norm_num

theorem F0 : 1 ≡ ∏ i ∈ Ico 1 1, i [MOD 156821579] := by rw [Ico_self, prod_empty]

def s1 : {_u : Unit // pr 156821579 6000 1 1 = 137573835} := ⟨(), by decide +kernel⟩

theorem F1 : 137573835 ≡ ∏ i ∈ Ico 1 384001, i [MOD 156821579] :=
  glue (segP 156821579 6000 1 384001 1 137573835 (by norm_num) s1.2) F0 (by norm_num) (by norm_num)

def s2 : {_u : Unit // pr 156821579 6000 384001 137573835 = 42497888} := ⟨(), by decide +kernel⟩

theorem F2 : 42497888 ≡ ∏ i ∈ Ico 1 768001, i [MOD 156821579] :=
  glue (segP 156821579 6000 384001 768001 137573835 42497888 (by norm_num) s2.2) F1 (by norm_num) (by norm_num)

def s3 : {_u : Unit // pr 156821579 4358 768001 42497888 = 31445154} := ⟨(), by decide +kernel⟩

theorem F3 : 31445154 ≡ ∏ i ∈ Ico 1 1046913, i [MOD 156821579] :=
  glue (segP 156821579 4358 768001 1046913 42497888 31445154 (by norm_num) s3.2) F2 (by norm_num) (by norm_num)

def s4 : {_u : Unit // lin 156821579 30 1046913 31445154 = 156821578} := ⟨(), by decide +kernel⟩

theorem F4 : 156821578 ≡ ∏ i ∈ Ico 1 1046943, i [MOD 156821579] :=
  glue (segL 156821579 1046913 1046943 31445154 156821578 (by norm_num) s4.2) F3 (by norm_num) (by norm_num)

theorem X1046942 : (1046942 ! : ZMod 156821579) = ((156821578 : ℕ) : ZMod 156821579) := fact_of F4

def s5 : {_u : Unit // pr 156821579 6000 1046943 156821578 = 109029629} := ⟨(), by decide +kernel⟩

theorem F5 : 109029629 ≡ ∏ i ∈ Ico 1 1430943, i [MOD 156821579] :=
  glue (segP 156821579 6000 1046943 1430943 156821578 109029629 (by norm_num) s5.2) F4 (by norm_num) (by norm_num)

def s6 : {_u : Unit // pr 156821579 6000 1430943 109029629 = 87179743} := ⟨(), by decide +kernel⟩

theorem F6 : 87179743 ≡ ∏ i ∈ Ico 1 1814943, i [MOD 156821579] :=
  glue (segP 156821579 6000 1430943 1814943 109029629 87179743 (by norm_num) s6.2) F5 (by norm_num) (by norm_num)

def s7 : {_u : Unit // pr 156821579 6000 1814943 87179743 = 156335029} := ⟨(), by decide +kernel⟩

theorem F7 : 156335029 ≡ ∏ i ∈ Ico 1 2198943, i [MOD 156821579] :=
  glue (segP 156821579 6000 1814943 2198943 87179743 156335029 (by norm_num) s7.2) F6 (by norm_num) (by norm_num)

def s8 : {_u : Unit // pr 156821579 6000 2198943 156335029 = 81500885} := ⟨(), by decide +kernel⟩

theorem F8 : 81500885 ≡ ∏ i ∈ Ico 1 2582943, i [MOD 156821579] :=
  glue (segP 156821579 6000 2198943 2582943 156335029 81500885 (by norm_num) s8.2) F7 (by norm_num) (by norm_num)

def s9 : {_u : Unit // pr 156821579 6000 2582943 81500885 = 24941434} := ⟨(), by decide +kernel⟩

theorem F9 : 24941434 ≡ ∏ i ∈ Ico 1 2966943, i [MOD 156821579] :=
  glue (segP 156821579 6000 2582943 2966943 81500885 24941434 (by norm_num) s9.2) F8 (by norm_num) (by norm_num)

def s10 : {_u : Unit // pr 156821579 6000 2966943 24941434 = 67853381} := ⟨(), by decide +kernel⟩

theorem F10 : 67853381 ≡ ∏ i ∈ Ico 1 3350943, i [MOD 156821579] :=
  glue (segP 156821579 6000 2966943 3350943 24941434 67853381 (by norm_num) s10.2) F9 (by norm_num) (by norm_num)

def s11 : {_u : Unit // pr 156821579 6000 3350943 67853381 = 120158339} := ⟨(), by decide +kernel⟩

theorem F11 : 120158339 ≡ ∏ i ∈ Ico 1 3734943, i [MOD 156821579] :=
  glue (segP 156821579 6000 3350943 3734943 67853381 120158339 (by norm_num) s11.2) F10 (by norm_num) (by norm_num)

def s12 : {_u : Unit // pr 156821579 6000 3734943 120158339 = 137113442} := ⟨(), by decide +kernel⟩

theorem F12 : 137113442 ≡ ∏ i ∈ Ico 1 4118943, i [MOD 156821579] :=
  glue (segP 156821579 6000 3734943 4118943 120158339 137113442 (by norm_num) s12.2) F11 (by norm_num) (by norm_num)

def s13 : {_u : Unit // pr 156821579 6000 4118943 137113442 = 145399209} := ⟨(), by decide +kernel⟩

theorem F13 : 145399209 ≡ ∏ i ∈ Ico 1 4502943, i [MOD 156821579] :=
  glue (segP 156821579 6000 4118943 4502943 137113442 145399209 (by norm_num) s13.2) F12 (by norm_num) (by norm_num)

def s14 : {_u : Unit // pr 156821579 6000 4502943 145399209 = 155752391} := ⟨(), by decide +kernel⟩

theorem F14 : 155752391 ≡ ∏ i ∈ Ico 1 4886943, i [MOD 156821579] :=
  glue (segP 156821579 6000 4502943 4886943 145399209 155752391 (by norm_num) s14.2) F13 (by norm_num) (by norm_num)

def s15 : {_u : Unit // pr 156821579 6000 4886943 155752391 = 110977659} := ⟨(), by decide +kernel⟩

theorem F15 : 110977659 ≡ ∏ i ∈ Ico 1 5270943, i [MOD 156821579] :=
  glue (segP 156821579 6000 4886943 5270943 155752391 110977659 (by norm_num) s15.2) F14 (by norm_num) (by norm_num)

def s16 : {_u : Unit // pr 156821579 6000 5270943 110977659 = 139021514} := ⟨(), by decide +kernel⟩

theorem F16 : 139021514 ≡ ∏ i ∈ Ico 1 5654943, i [MOD 156821579] :=
  glue (segP 156821579 6000 5270943 5654943 110977659 139021514 (by norm_num) s16.2) F15 (by norm_num) (by norm_num)

def s17 : {_u : Unit // pr 156821579 6000 5654943 139021514 = 23640826} := ⟨(), by decide +kernel⟩

theorem F17 : 23640826 ≡ ∏ i ∈ Ico 1 6038943, i [MOD 156821579] :=
  glue (segP 156821579 6000 5654943 6038943 139021514 23640826 (by norm_num) s17.2) F16 (by norm_num) (by norm_num)

def s18 : {_u : Unit // pr 156821579 6000 6038943 23640826 = 58971865} := ⟨(), by decide +kernel⟩

theorem F18 : 58971865 ≡ ∏ i ∈ Ico 1 6422943, i [MOD 156821579] :=
  glue (segP 156821579 6000 6038943 6422943 23640826 58971865 (by norm_num) s18.2) F17 (by norm_num) (by norm_num)

def s19 : {_u : Unit // pr 156821579 6000 6422943 58971865 = 133901170} := ⟨(), by decide +kernel⟩

theorem F19 : 133901170 ≡ ∏ i ∈ Ico 1 6806943, i [MOD 156821579] :=
  glue (segP 156821579 6000 6422943 6806943 58971865 133901170 (by norm_num) s19.2) F18 (by norm_num) (by norm_num)

def s20 : {_u : Unit // pr 156821579 6000 6806943 133901170 = 10013126} := ⟨(), by decide +kernel⟩

theorem F20 : 10013126 ≡ ∏ i ∈ Ico 1 7190943, i [MOD 156821579] :=
  glue (segP 156821579 6000 6806943 7190943 133901170 10013126 (by norm_num) s20.2) F19 (by norm_num) (by norm_num)

def s21 : {_u : Unit // pr 156821579 6000 7190943 10013126 = 61588201} := ⟨(), by decide +kernel⟩

theorem F21 : 61588201 ≡ ∏ i ∈ Ico 1 7574943, i [MOD 156821579] :=
  glue (segP 156821579 6000 7190943 7574943 10013126 61588201 (by norm_num) s21.2) F20 (by norm_num) (by norm_num)

def s22 : {_u : Unit // pr 156821579 6000 7574943 61588201 = 103000921} := ⟨(), by decide +kernel⟩

theorem F22 : 103000921 ≡ ∏ i ∈ Ico 1 7958943, i [MOD 156821579] :=
  glue (segP 156821579 6000 7574943 7958943 61588201 103000921 (by norm_num) s22.2) F21 (by norm_num) (by norm_num)

def s23 : {_u : Unit // pr 156821579 6000 7958943 103000921 = 70854696} := ⟨(), by decide +kernel⟩

theorem F23 : 70854696 ≡ ∏ i ∈ Ico 1 8342943, i [MOD 156821579] :=
  glue (segP 156821579 6000 7958943 8342943 103000921 70854696 (by norm_num) s23.2) F22 (by norm_num) (by norm_num)

def s24 : {_u : Unit // pr 156821579 6000 8342943 70854696 = 19688588} := ⟨(), by decide +kernel⟩

theorem F24 : 19688588 ≡ ∏ i ∈ Ico 1 8726943, i [MOD 156821579] :=
  glue (segP 156821579 6000 8342943 8726943 70854696 19688588 (by norm_num) s24.2) F23 (by norm_num) (by norm_num)

def s25 : {_u : Unit // pr 156821579 6000 8726943 19688588 = 95562034} := ⟨(), by decide +kernel⟩

theorem F25 : 95562034 ≡ ∏ i ∈ Ico 1 9110943, i [MOD 156821579] :=
  glue (segP 156821579 6000 8726943 9110943 19688588 95562034 (by norm_num) s25.2) F24 (by norm_num) (by norm_num)

def s26 : {_u : Unit // pr 156821579 6000 9110943 95562034 = 126811745} := ⟨(), by decide +kernel⟩

theorem F26 : 126811745 ≡ ∏ i ∈ Ico 1 9494943, i [MOD 156821579] :=
  glue (segP 156821579 6000 9110943 9494943 95562034 126811745 (by norm_num) s26.2) F25 (by norm_num) (by norm_num)

def s27 : {_u : Unit // pr 156821579 6000 9494943 126811745 = 15860654} := ⟨(), by decide +kernel⟩

theorem F27 : 15860654 ≡ ∏ i ∈ Ico 1 9878943, i [MOD 156821579] :=
  glue (segP 156821579 6000 9494943 9878943 126811745 15860654 (by norm_num) s27.2) F26 (by norm_num) (by norm_num)

def s28 : {_u : Unit // pr 156821579 6000 9878943 15860654 = 145956255} := ⟨(), by decide +kernel⟩

theorem F28 : 145956255 ≡ ∏ i ∈ Ico 1 10262943, i [MOD 156821579] :=
  glue (segP 156821579 6000 9878943 10262943 15860654 145956255 (by norm_num) s28.2) F27 (by norm_num) (by norm_num)

def s29 : {_u : Unit // pr 156821579 6000 10262943 145956255 = 133466040} := ⟨(), by decide +kernel⟩

theorem F29 : 133466040 ≡ ∏ i ∈ Ico 1 10646943, i [MOD 156821579] :=
  glue (segP 156821579 6000 10262943 10646943 145956255 133466040 (by norm_num) s29.2) F28 (by norm_num) (by norm_num)

def s30 : {_u : Unit // pr 156821579 6000 10646943 133466040 = 51247780} := ⟨(), by decide +kernel⟩

theorem F30 : 51247780 ≡ ∏ i ∈ Ico 1 11030943, i [MOD 156821579] :=
  glue (segP 156821579 6000 10646943 11030943 133466040 51247780 (by norm_num) s30.2) F29 (by norm_num) (by norm_num)

def s31 : {_u : Unit // pr 156821579 6000 11030943 51247780 = 38659173} := ⟨(), by decide +kernel⟩

theorem F31 : 38659173 ≡ ∏ i ∈ Ico 1 11414943, i [MOD 156821579] :=
  glue (segP 156821579 6000 11030943 11414943 51247780 38659173 (by norm_num) s31.2) F30 (by norm_num) (by norm_num)

def s32 : {_u : Unit // pr 156821579 6000 11414943 38659173 = 69412982} := ⟨(), by decide +kernel⟩

theorem F32 : 69412982 ≡ ∏ i ∈ Ico 1 11798943, i [MOD 156821579] :=
  glue (segP 156821579 6000 11414943 11798943 38659173 69412982 (by norm_num) s32.2) F31 (by norm_num) (by norm_num)

def s33 : {_u : Unit // pr 156821579 6000 11798943 69412982 = 73237884} := ⟨(), by decide +kernel⟩

theorem F33 : 73237884 ≡ ∏ i ∈ Ico 1 12182943, i [MOD 156821579] :=
  glue (segP 156821579 6000 11798943 12182943 69412982 73237884 (by norm_num) s33.2) F32 (by norm_num) (by norm_num)

def s34 : {_u : Unit // pr 156821579 6000 12182943 73237884 = 49502332} := ⟨(), by decide +kernel⟩

theorem F34 : 49502332 ≡ ∏ i ∈ Ico 1 12566943, i [MOD 156821579] :=
  glue (segP 156821579 6000 12182943 12566943 73237884 49502332 (by norm_num) s34.2) F33 (by norm_num) (by norm_num)

def s35 : {_u : Unit // pr 156821579 6000 12566943 49502332 = 67647478} := ⟨(), by decide +kernel⟩

theorem F35 : 67647478 ≡ ∏ i ∈ Ico 1 12950943, i [MOD 156821579] :=
  glue (segP 156821579 6000 12566943 12950943 49502332 67647478 (by norm_num) s35.2) F34 (by norm_num) (by norm_num)

def s36 : {_u : Unit // pr 156821579 6000 12950943 67647478 = 36949766} := ⟨(), by decide +kernel⟩

theorem F36 : 36949766 ≡ ∏ i ∈ Ico 1 13334943, i [MOD 156821579] :=
  glue (segP 156821579 6000 12950943 13334943 67647478 36949766 (by norm_num) s36.2) F35 (by norm_num) (by norm_num)

def s37 : {_u : Unit // pr 156821579 6000 13334943 36949766 = 147827264} := ⟨(), by decide +kernel⟩

theorem F37 : 147827264 ≡ ∏ i ∈ Ico 1 13718943, i [MOD 156821579] :=
  glue (segP 156821579 6000 13334943 13718943 36949766 147827264 (by norm_num) s37.2) F36 (by norm_num) (by norm_num)

def s38 : {_u : Unit // pr 156821579 6000 13718943 147827264 = 23480156} := ⟨(), by decide +kernel⟩

theorem F38 : 23480156 ≡ ∏ i ∈ Ico 1 14102943, i [MOD 156821579] :=
  glue (segP 156821579 6000 13718943 14102943 147827264 23480156 (by norm_num) s38.2) F37 (by norm_num) (by norm_num)

def s39 : {_u : Unit // pr 156821579 6000 14102943 23480156 = 3620915} := ⟨(), by decide +kernel⟩

theorem F39 : 3620915 ≡ ∏ i ∈ Ico 1 14486943, i [MOD 156821579] :=
  glue (segP 156821579 6000 14102943 14486943 23480156 3620915 (by norm_num) s39.2) F38 (by norm_num) (by norm_num)

def s40 : {_u : Unit // pr 156821579 6000 14486943 3620915 = 38674997} := ⟨(), by decide +kernel⟩

theorem F40 : 38674997 ≡ ∏ i ∈ Ico 1 14870943, i [MOD 156821579] :=
  glue (segP 156821579 6000 14486943 14870943 3620915 38674997 (by norm_num) s40.2) F39 (by norm_num) (by norm_num)

def s41 : {_u : Unit // pr 156821579 6000 14870943 38674997 = 36018442} := ⟨(), by decide +kernel⟩

theorem F41 : 36018442 ≡ ∏ i ∈ Ico 1 15254943, i [MOD 156821579] :=
  glue (segP 156821579 6000 14870943 15254943 38674997 36018442 (by norm_num) s41.2) F40 (by norm_num) (by norm_num)

def s42 : {_u : Unit // pr 156821579 1928 15254943 36018442 = 140338306} := ⟨(), by decide +kernel⟩

theorem F42 : 140338306 ≡ ∏ i ∈ Ico 1 15378335, i [MOD 156821579] :=
  glue (segP 156821579 1928 15254943 15378335 36018442 140338306 (by norm_num) s42.2) F41 (by norm_num) (by norm_num)

def s43 : {_u : Unit // lin 156821579 55 15378335 140338306 = 1} := ⟨(), by decide +kernel⟩

theorem F43 : 1 ≡ ∏ i ∈ Ico 1 15378390, i [MOD 156821579] :=
  glue (segL 156821579 15378335 15378390 140338306 1 (by norm_num) s43.2) F42 (by norm_num) (by norm_num)

theorem X15378389 : (15378389 ! : ZMod 156821579) = ((1 : ℕ) : ZMod 156821579) := fact_of F43

def s44 : {_u : Unit // pr 156821579 6000 15378390 1 = 152266719} := ⟨(), by decide +kernel⟩

theorem F44 : 152266719 ≡ ∏ i ∈ Ico 1 15762390, i [MOD 156821579] :=
  glue (segP 156821579 6000 15378390 15762390 1 152266719 (by norm_num) s44.2) F43 (by norm_num) (by norm_num)

def s45 : {_u : Unit // pr 156821579 6000 15762390 152266719 = 142895903} := ⟨(), by decide +kernel⟩

theorem F45 : 142895903 ≡ ∏ i ∈ Ico 1 16146390, i [MOD 156821579] :=
  glue (segP 156821579 6000 15762390 16146390 152266719 142895903 (by norm_num) s45.2) F44 (by norm_num) (by norm_num)

def s46 : {_u : Unit // pr 156821579 6000 16146390 142895903 = 119901130} := ⟨(), by decide +kernel⟩

theorem F46 : 119901130 ≡ ∏ i ∈ Ico 1 16530390, i [MOD 156821579] :=
  glue (segP 156821579 6000 16146390 16530390 142895903 119901130 (by norm_num) s46.2) F45 (by norm_num) (by norm_num)

def s47 : {_u : Unit // pr 156821579 6000 16530390 119901130 = 100478735} := ⟨(), by decide +kernel⟩

theorem F47 : 100478735 ≡ ∏ i ∈ Ico 1 16914390, i [MOD 156821579] :=
  glue (segP 156821579 6000 16530390 16914390 119901130 100478735 (by norm_num) s47.2) F46 (by norm_num) (by norm_num)

def s48 : {_u : Unit // pr 156821579 6000 16914390 100478735 = 146767725} := ⟨(), by decide +kernel⟩

theorem F48 : 146767725 ≡ ∏ i ∈ Ico 1 17298390, i [MOD 156821579] :=
  glue (segP 156821579 6000 16914390 17298390 100478735 146767725 (by norm_num) s48.2) F47 (by norm_num) (by norm_num)

def s49 : {_u : Unit // pr 156821579 6000 17298390 146767725 = 119131421} := ⟨(), by decide +kernel⟩

theorem F49 : 119131421 ≡ ∏ i ∈ Ico 1 17682390, i [MOD 156821579] :=
  glue (segP 156821579 6000 17298390 17682390 146767725 119131421 (by norm_num) s49.2) F48 (by norm_num) (by norm_num)

def s50 : {_u : Unit // pr 156821579 6000 17682390 119131421 = 147698182} := ⟨(), by decide +kernel⟩

theorem F50 : 147698182 ≡ ∏ i ∈ Ico 1 18066390, i [MOD 156821579] :=
  glue (segP 156821579 6000 17682390 18066390 119131421 147698182 (by norm_num) s50.2) F49 (by norm_num) (by norm_num)

def s51 : {_u : Unit // pr 156821579 6000 18066390 147698182 = 107151047} := ⟨(), by decide +kernel⟩

theorem F51 : 107151047 ≡ ∏ i ∈ Ico 1 18450390, i [MOD 156821579] :=
  glue (segP 156821579 6000 18066390 18450390 147698182 107151047 (by norm_num) s51.2) F50 (by norm_num) (by norm_num)

def s52 : {_u : Unit // pr 156821579 6000 18450390 107151047 = 101494265} := ⟨(), by decide +kernel⟩

theorem F52 : 101494265 ≡ ∏ i ∈ Ico 1 18834390, i [MOD 156821579] :=
  glue (segP 156821579 6000 18450390 18834390 107151047 101494265 (by norm_num) s52.2) F51 (by norm_num) (by norm_num)

def s53 : {_u : Unit // pr 156821579 6000 18834390 101494265 = 55496878} := ⟨(), by decide +kernel⟩

theorem F53 : 55496878 ≡ ∏ i ∈ Ico 1 19218390, i [MOD 156821579] :=
  glue (segP 156821579 6000 18834390 19218390 101494265 55496878 (by norm_num) s53.2) F52 (by norm_num) (by norm_num)

def s54 : {_u : Unit // pr 156821579 6000 19218390 55496878 = 42264217} := ⟨(), by decide +kernel⟩

theorem F54 : 42264217 ≡ ∏ i ∈ Ico 1 19602390, i [MOD 156821579] :=
  glue (segP 156821579 6000 19218390 19602390 55496878 42264217 (by norm_num) s54.2) F53 (by norm_num) (by norm_num)

def s55 : {_u : Unit // pr 156821579 6000 19602390 42264217 = 56012598} := ⟨(), by decide +kernel⟩

theorem F55 : 56012598 ≡ ∏ i ∈ Ico 1 19986390, i [MOD 156821579] :=
  glue (segP 156821579 6000 19602390 19986390 42264217 56012598 (by norm_num) s55.2) F54 (by norm_num) (by norm_num)

def s56 : {_u : Unit // pr 156821579 6000 19986390 56012598 = 85319623} := ⟨(), by decide +kernel⟩

theorem F56 : 85319623 ≡ ∏ i ∈ Ico 1 20370390, i [MOD 156821579] :=
  glue (segP 156821579 6000 19986390 20370390 56012598 85319623 (by norm_num) s56.2) F55 (by norm_num) (by norm_num)

def s57 : {_u : Unit // pr 156821579 6000 20370390 85319623 = 77138292} := ⟨(), by decide +kernel⟩

theorem F57 : 77138292 ≡ ∏ i ∈ Ico 1 20754390, i [MOD 156821579] :=
  glue (segP 156821579 6000 20370390 20754390 85319623 77138292 (by norm_num) s57.2) F56 (by norm_num) (by norm_num)

def s58 : {_u : Unit // pr 156821579 6000 20754390 77138292 = 135913681} := ⟨(), by decide +kernel⟩

theorem F58 : 135913681 ≡ ∏ i ∈ Ico 1 21138390, i [MOD 156821579] :=
  glue (segP 156821579 6000 20754390 21138390 77138292 135913681 (by norm_num) s58.2) F57 (by norm_num) (by norm_num)

def s59 : {_u : Unit // pr 156821579 6000 21138390 135913681 = 24785870} := ⟨(), by decide +kernel⟩

theorem F59 : 24785870 ≡ ∏ i ∈ Ico 1 21522390, i [MOD 156821579] :=
  glue (segP 156821579 6000 21138390 21522390 135913681 24785870 (by norm_num) s59.2) F58 (by norm_num) (by norm_num)

def s60 : {_u : Unit // pr 156821579 6000 21522390 24785870 = 83285334} := ⟨(), by decide +kernel⟩

theorem F60 : 83285334 ≡ ∏ i ∈ Ico 1 21906390, i [MOD 156821579] :=
  glue (segP 156821579 6000 21522390 21906390 24785870 83285334 (by norm_num) s60.2) F59 (by norm_num) (by norm_num)

def s61 : {_u : Unit // pr 156821579 6000 21906390 83285334 = 121415282} := ⟨(), by decide +kernel⟩

theorem F61 : 121415282 ≡ ∏ i ∈ Ico 1 22290390, i [MOD 156821579] :=
  glue (segP 156821579 6000 21906390 22290390 83285334 121415282 (by norm_num) s61.2) F60 (by norm_num) (by norm_num)

def s62 : {_u : Unit // pr 156821579 6000 22290390 121415282 = 35374440} := ⟨(), by decide +kernel⟩

theorem F62 : 35374440 ≡ ∏ i ∈ Ico 1 22674390, i [MOD 156821579] :=
  glue (segP 156821579 6000 22290390 22674390 121415282 35374440 (by norm_num) s62.2) F61 (by norm_num) (by norm_num)

def s63 : {_u : Unit // pr 156821579 6000 22674390 35374440 = 96579691} := ⟨(), by decide +kernel⟩

theorem F63 : 96579691 ≡ ∏ i ∈ Ico 1 23058390, i [MOD 156821579] :=
  glue (segP 156821579 6000 22674390 23058390 35374440 96579691 (by norm_num) s63.2) F62 (by norm_num) (by norm_num)

def s64 : {_u : Unit // pr 156821579 6000 23058390 96579691 = 98483522} := ⟨(), by decide +kernel⟩

theorem F64 : 98483522 ≡ ∏ i ∈ Ico 1 23442390, i [MOD 156821579] :=
  glue (segP 156821579 6000 23058390 23442390 96579691 98483522 (by norm_num) s64.2) F63 (by norm_num) (by norm_num)

def s65 : {_u : Unit // pr 156821579 6000 23442390 98483522 = 153306590} := ⟨(), by decide +kernel⟩

theorem F65 : 153306590 ≡ ∏ i ∈ Ico 1 23826390, i [MOD 156821579] :=
  glue (segP 156821579 6000 23442390 23826390 98483522 153306590 (by norm_num) s65.2) F64 (by norm_num) (by norm_num)

def s66 : {_u : Unit // pr 156821579 6000 23826390 153306590 = 98670034} := ⟨(), by decide +kernel⟩

theorem F66 : 98670034 ≡ ∏ i ∈ Ico 1 24210390, i [MOD 156821579] :=
  glue (segP 156821579 6000 23826390 24210390 153306590 98670034 (by norm_num) s66.2) F65 (by norm_num) (by norm_num)

def s67 : {_u : Unit // pr 156821579 6000 24210390 98670034 = 31626956} := ⟨(), by decide +kernel⟩

theorem F67 : 31626956 ≡ ∏ i ∈ Ico 1 24594390, i [MOD 156821579] :=
  glue (segP 156821579 6000 24210390 24594390 98670034 31626956 (by norm_num) s67.2) F66 (by norm_num) (by norm_num)

def s68 : {_u : Unit // pr 156821579 6000 24594390 31626956 = 15630290} := ⟨(), by decide +kernel⟩

theorem F68 : 15630290 ≡ ∏ i ∈ Ico 1 24978390, i [MOD 156821579] :=
  glue (segP 156821579 6000 24594390 24978390 31626956 15630290 (by norm_num) s68.2) F67 (by norm_num) (by norm_num)

def s69 : {_u : Unit // pr 156821579 6000 24978390 15630290 = 131519600} := ⟨(), by decide +kernel⟩

theorem F69 : 131519600 ≡ ∏ i ∈ Ico 1 25362390, i [MOD 156821579] :=
  glue (segP 156821579 6000 24978390 25362390 15630290 131519600 (by norm_num) s69.2) F68 (by norm_num) (by norm_num)

def s70 : {_u : Unit // pr 156821579 6000 25362390 131519600 = 136442474} := ⟨(), by decide +kernel⟩

theorem F70 : 136442474 ≡ ∏ i ∈ Ico 1 25746390, i [MOD 156821579] :=
  glue (segP 156821579 6000 25362390 25746390 131519600 136442474 (by norm_num) s70.2) F69 (by norm_num) (by norm_num)

def s71 : {_u : Unit // pr 156821579 6000 25746390 136442474 = 87492292} := ⟨(), by decide +kernel⟩

theorem F71 : 87492292 ≡ ∏ i ∈ Ico 1 26130390, i [MOD 156821579] :=
  glue (segP 156821579 6000 25746390 26130390 136442474 87492292 (by norm_num) s71.2) F70 (by norm_num) (by norm_num)

def s72 : {_u : Unit // pr 156821579 6000 26130390 87492292 = 99568607} := ⟨(), by decide +kernel⟩

theorem F72 : 99568607 ≡ ∏ i ∈ Ico 1 26514390, i [MOD 156821579] :=
  glue (segP 156821579 6000 26130390 26514390 87492292 99568607 (by norm_num) s72.2) F71 (by norm_num) (by norm_num)

def s73 : {_u : Unit // pr 156821579 6000 26514390 99568607 = 117617472} := ⟨(), by decide +kernel⟩

theorem F73 : 117617472 ≡ ∏ i ∈ Ico 1 26898390, i [MOD 156821579] :=
  glue (segP 156821579 6000 26514390 26898390 99568607 117617472 (by norm_num) s73.2) F72 (by norm_num) (by norm_num)

def s74 : {_u : Unit // pr 156821579 6000 26898390 117617472 = 73641073} := ⟨(), by decide +kernel⟩

theorem F74 : 73641073 ≡ ∏ i ∈ Ico 1 27282390, i [MOD 156821579] :=
  glue (segP 156821579 6000 26898390 27282390 117617472 73641073 (by norm_num) s74.2) F73 (by norm_num) (by norm_num)

def s75 : {_u : Unit // pr 156821579 6000 27282390 73641073 = 108168434} := ⟨(), by decide +kernel⟩

theorem F75 : 108168434 ≡ ∏ i ∈ Ico 1 27666390, i [MOD 156821579] :=
  glue (segP 156821579 6000 27282390 27666390 73641073 108168434 (by norm_num) s75.2) F74 (by norm_num) (by norm_num)

def s76 : {_u : Unit // pr 156821579 6000 27666390 108168434 = 134491610} := ⟨(), by decide +kernel⟩

theorem F76 : 134491610 ≡ ∏ i ∈ Ico 1 28050390, i [MOD 156821579] :=
  glue (segP 156821579 6000 27666390 28050390 108168434 134491610 (by norm_num) s76.2) F75 (by norm_num) (by norm_num)

def s77 : {_u : Unit // pr 156821579 6000 28050390 134491610 = 78031586} := ⟨(), by decide +kernel⟩

theorem F77 : 78031586 ≡ ∏ i ∈ Ico 1 28434390, i [MOD 156821579] :=
  glue (segP 156821579 6000 28050390 28434390 134491610 78031586 (by norm_num) s77.2) F76 (by norm_num) (by norm_num)

def s78 : {_u : Unit // pr 156821579 6000 28434390 78031586 = 78568881} := ⟨(), by decide +kernel⟩

theorem F78 : 78568881 ≡ ∏ i ∈ Ico 1 28818390, i [MOD 156821579] :=
  glue (segP 156821579 6000 28434390 28818390 78031586 78568881 (by norm_num) s78.2) F77 (by norm_num) (by norm_num)

def s79 : {_u : Unit // pr 156821579 6000 28818390 78568881 = 30146793} := ⟨(), by decide +kernel⟩

theorem F79 : 30146793 ≡ ∏ i ∈ Ico 1 29202390, i [MOD 156821579] :=
  glue (segP 156821579 6000 28818390 29202390 78568881 30146793 (by norm_num) s79.2) F78 (by norm_num) (by norm_num)

def s80 : {_u : Unit // pr 156821579 6000 29202390 30146793 = 904418} := ⟨(), by decide +kernel⟩

theorem F80 : 904418 ≡ ∏ i ∈ Ico 1 29586390, i [MOD 156821579] :=
  glue (segP 156821579 6000 29202390 29586390 30146793 904418 (by norm_num) s80.2) F79 (by norm_num) (by norm_num)

def s81 : {_u : Unit // pr 156821579 6000 29586390 904418 = 17846217} := ⟨(), by decide +kernel⟩

theorem F81 : 17846217 ≡ ∏ i ∈ Ico 1 29970390, i [MOD 156821579] :=
  glue (segP 156821579 6000 29586390 29970390 904418 17846217 (by norm_num) s81.2) F80 (by norm_num) (by norm_num)

def s82 : {_u : Unit // pr 156821579 6000 29970390 17846217 = 49421573} := ⟨(), by decide +kernel⟩

theorem F82 : 49421573 ≡ ∏ i ∈ Ico 1 30354390, i [MOD 156821579] :=
  glue (segP 156821579 6000 29970390 30354390 17846217 49421573 (by norm_num) s82.2) F81 (by norm_num) (by norm_num)

def s83 : {_u : Unit // pr 156821579 6000 30354390 49421573 = 53943786} := ⟨(), by decide +kernel⟩

theorem F83 : 53943786 ≡ ∏ i ∈ Ico 1 30738390, i [MOD 156821579] :=
  glue (segP 156821579 6000 30354390 30738390 49421573 53943786 (by norm_num) s83.2) F82 (by norm_num) (by norm_num)

def s84 : {_u : Unit // pr 156821579 6000 30738390 53943786 = 9326820} := ⟨(), by decide +kernel⟩

theorem F84 : 9326820 ≡ ∏ i ∈ Ico 1 31122390, i [MOD 156821579] :=
  glue (segP 156821579 6000 30738390 31122390 53943786 9326820 (by norm_num) s84.2) F83 (by norm_num) (by norm_num)

def s85 : {_u : Unit // pr 156821579 6000 31122390 9326820 = 68081515} := ⟨(), by decide +kernel⟩

theorem F85 : 68081515 ≡ ∏ i ∈ Ico 1 31506390, i [MOD 156821579] :=
  glue (segP 156821579 6000 31122390 31506390 9326820 68081515 (by norm_num) s85.2) F84 (by norm_num) (by norm_num)

def s86 : {_u : Unit // pr 156821579 6000 31506390 68081515 = 95032929} := ⟨(), by decide +kernel⟩

theorem F86 : 95032929 ≡ ∏ i ∈ Ico 1 31890390, i [MOD 156821579] :=
  glue (segP 156821579 6000 31506390 31890390 68081515 95032929 (by norm_num) s86.2) F85 (by norm_num) (by norm_num)

def s87 : {_u : Unit // pr 156821579 6000 31890390 95032929 = 72013960} := ⟨(), by decide +kernel⟩

theorem F87 : 72013960 ≡ ∏ i ∈ Ico 1 32274390, i [MOD 156821579] :=
  glue (segP 156821579 6000 31890390 32274390 95032929 72013960 (by norm_num) s87.2) F86 (by norm_num) (by norm_num)

def s88 : {_u : Unit // pr 156821579 6000 32274390 72013960 = 129886082} := ⟨(), by decide +kernel⟩

theorem F88 : 129886082 ≡ ∏ i ∈ Ico 1 32658390, i [MOD 156821579] :=
  glue (segP 156821579 6000 32274390 32658390 72013960 129886082 (by norm_num) s88.2) F87 (by norm_num) (by norm_num)

def s89 : {_u : Unit // pr 156821579 6000 32658390 129886082 = 7204092} := ⟨(), by decide +kernel⟩

theorem F89 : 7204092 ≡ ∏ i ∈ Ico 1 33042390, i [MOD 156821579] :=
  glue (segP 156821579 6000 32658390 33042390 129886082 7204092 (by norm_num) s89.2) F88 (by norm_num) (by norm_num)

def s90 : {_u : Unit // pr 156821579 6000 33042390 7204092 = 1669777} := ⟨(), by decide +kernel⟩

theorem F90 : 1669777 ≡ ∏ i ∈ Ico 1 33426390, i [MOD 156821579] :=
  glue (segP 156821579 6000 33042390 33426390 7204092 1669777 (by norm_num) s90.2) F89 (by norm_num) (by norm_num)

def s91 : {_u : Unit // pr 156821579 6000 33426390 1669777 = 7833744} := ⟨(), by decide +kernel⟩

theorem F91 : 7833744 ≡ ∏ i ∈ Ico 1 33810390, i [MOD 156821579] :=
  glue (segP 156821579 6000 33426390 33810390 1669777 7833744 (by norm_num) s91.2) F90 (by norm_num) (by norm_num)

def s92 : {_u : Unit // pr 156821579 5740 33810390 7833744 = 135612629} := ⟨(), by decide +kernel⟩

theorem F92 : 135612629 ≡ ∏ i ∈ Ico 1 34177750, i [MOD 156821579] :=
  glue (segP 156821579 5740 33810390 34177750 7833744 135612629 (by norm_num) s92.2) F91 (by norm_num) (by norm_num)

def s93 : {_u : Unit // lin 156821579 45 34177750 135612629 = 156821578} := ⟨(), by decide +kernel⟩

theorem F93 : 156821578 ≡ ∏ i ∈ Ico 1 34177795, i [MOD 156821579] :=
  glue (segL 156821579 34177750 34177795 135612629 156821578 (by norm_num) s93.2) F92 (by norm_num) (by norm_num)

theorem X34177794 : (34177794 ! : ZMod 156821579) = ((156821578 : ℕ) : ZMod 156821579) := fact_of F93

def s94 : {_u : Unit // pr 156821579 6000 34177795 156821578 = 32283490} := ⟨(), by decide +kernel⟩

theorem F94 : 32283490 ≡ ∏ i ∈ Ico 1 34561795, i [MOD 156821579] :=
  glue (segP 156821579 6000 34177795 34561795 156821578 32283490 (by norm_num) s94.2) F93 (by norm_num) (by norm_num)

def s95 : {_u : Unit // pr 156821579 6000 34561795 32283490 = 104360161} := ⟨(), by decide +kernel⟩

theorem F95 : 104360161 ≡ ∏ i ∈ Ico 1 34945795, i [MOD 156821579] :=
  glue (segP 156821579 6000 34561795 34945795 32283490 104360161 (by norm_num) s95.2) F94 (by norm_num) (by norm_num)

def s96 : {_u : Unit // pr 156821579 6000 34945795 104360161 = 148139389} := ⟨(), by decide +kernel⟩

theorem F96 : 148139389 ≡ ∏ i ∈ Ico 1 35329795, i [MOD 156821579] :=
  glue (segP 156821579 6000 34945795 35329795 104360161 148139389 (by norm_num) s96.2) F95 (by norm_num) (by norm_num)

def s97 : {_u : Unit // pr 156821579 6000 35329795 148139389 = 96494515} := ⟨(), by decide +kernel⟩

theorem F97 : 96494515 ≡ ∏ i ∈ Ico 1 35713795, i [MOD 156821579] :=
  glue (segP 156821579 6000 35329795 35713795 148139389 96494515 (by norm_num) s97.2) F96 (by norm_num) (by norm_num)

def s98 : {_u : Unit // pr 156821579 6000 35713795 96494515 = 30420238} := ⟨(), by decide +kernel⟩

theorem F98 : 30420238 ≡ ∏ i ∈ Ico 1 36097795, i [MOD 156821579] :=
  glue (segP 156821579 6000 35713795 36097795 96494515 30420238 (by norm_num) s98.2) F97 (by norm_num) (by norm_num)

def s99 : {_u : Unit // pr 156821579 6000 36097795 30420238 = 47232515} := ⟨(), by decide +kernel⟩

theorem F99 : 47232515 ≡ ∏ i ∈ Ico 1 36481795, i [MOD 156821579] :=
  glue (segP 156821579 6000 36097795 36481795 30420238 47232515 (by norm_num) s99.2) F98 (by norm_num) (by norm_num)

def s100 : {_u : Unit // pr 156821579 6000 36481795 47232515 = 8527794} := ⟨(), by decide +kernel⟩

theorem F100 : 8527794 ≡ ∏ i ∈ Ico 1 36865795, i [MOD 156821579] :=
  glue (segP 156821579 6000 36481795 36865795 47232515 8527794 (by norm_num) s100.2) F99 (by norm_num) (by norm_num)

def s101 : {_u : Unit // pr 156821579 6000 36865795 8527794 = 93157155} := ⟨(), by decide +kernel⟩

theorem F101 : 93157155 ≡ ∏ i ∈ Ico 1 37249795, i [MOD 156821579] :=
  glue (segP 156821579 6000 36865795 37249795 8527794 93157155 (by norm_num) s101.2) F100 (by norm_num) (by norm_num)

def s102 : {_u : Unit // pr 156821579 6000 37249795 93157155 = 58893585} := ⟨(), by decide +kernel⟩

theorem F102 : 58893585 ≡ ∏ i ∈ Ico 1 37633795, i [MOD 156821579] :=
  glue (segP 156821579 6000 37249795 37633795 93157155 58893585 (by norm_num) s102.2) F101 (by norm_num) (by norm_num)

def s103 : {_u : Unit // pr 156821579 6000 37633795 58893585 = 121303266} := ⟨(), by decide +kernel⟩

theorem F103 : 121303266 ≡ ∏ i ∈ Ico 1 38017795, i [MOD 156821579] :=
  glue (segP 156821579 6000 37633795 38017795 58893585 121303266 (by norm_num) s103.2) F102 (by norm_num) (by norm_num)

def s104 : {_u : Unit // pr 156821579 6000 38017795 121303266 = 99981348} := ⟨(), by decide +kernel⟩

theorem F104 : 99981348 ≡ ∏ i ∈ Ico 1 38401795, i [MOD 156821579] :=
  glue (segP 156821579 6000 38017795 38401795 121303266 99981348 (by norm_num) s104.2) F103 (by norm_num) (by norm_num)

def s105 : {_u : Unit // pr 156821579 6000 38401795 99981348 = 27282717} := ⟨(), by decide +kernel⟩

theorem F105 : 27282717 ≡ ∏ i ∈ Ico 1 38785795, i [MOD 156821579] :=
  glue (segP 156821579 6000 38401795 38785795 99981348 27282717 (by norm_num) s105.2) F104 (by norm_num) (by norm_num)

def s106 : {_u : Unit // pr 156821579 2900 38785795 27282717 = 110019297} := ⟨(), by decide +kernel⟩

theorem F106 : 110019297 ≡ ∏ i ∈ Ico 1 38971395, i [MOD 156821579] :=
  glue (segP 156821579 2900 38785795 38971395 27282717 110019297 (by norm_num) s106.2) F105 (by norm_num) (by norm_num)

def s107 : {_u : Unit // lin 156821579 46 38971395 110019297 = 1} := ⟨(), by decide +kernel⟩

theorem F107 : 1 ≡ ∏ i ∈ Ico 1 38971441, i [MOD 156821579] :=
  glue (segL 156821579 38971395 38971441 110019297 1 (by norm_num) s107.2) F106 (by norm_num) (by norm_num)

theorem X38971440 : (38971440 ! : ZMod 156821579) = ((1 : ℕ) : ZMod 156821579) := fact_of F107

def s108 : {_u : Unit // pr 156821579 6000 38971441 1 = 127936915} := ⟨(), by decide +kernel⟩

theorem F108 : 127936915 ≡ ∏ i ∈ Ico 1 39355441, i [MOD 156821579] :=
  glue (segP 156821579 6000 38971441 39355441 1 127936915 (by norm_num) s108.2) F107 (by norm_num) (by norm_num)

def s109 : {_u : Unit // pr 156821579 6000 39355441 127936915 = 148048322} := ⟨(), by decide +kernel⟩

theorem F109 : 148048322 ≡ ∏ i ∈ Ico 1 39739441, i [MOD 156821579] :=
  glue (segP 156821579 6000 39355441 39739441 127936915 148048322 (by norm_num) s109.2) F108 (by norm_num) (by norm_num)

def s110 : {_u : Unit // pr 156821579 6000 39739441 148048322 = 133308876} := ⟨(), by decide +kernel⟩

theorem F110 : 133308876 ≡ ∏ i ∈ Ico 1 40123441, i [MOD 156821579] :=
  glue (segP 156821579 6000 39739441 40123441 148048322 133308876 (by norm_num) s110.2) F109 (by norm_num) (by norm_num)

def s111 : {_u : Unit // pr 156821579 6000 40123441 133308876 = 2398401} := ⟨(), by decide +kernel⟩

theorem F111 : 2398401 ≡ ∏ i ∈ Ico 1 40507441, i [MOD 156821579] :=
  glue (segP 156821579 6000 40123441 40507441 133308876 2398401 (by norm_num) s111.2) F110 (by norm_num) (by norm_num)

def s112 : {_u : Unit // pr 156821579 6000 40507441 2398401 = 28128131} := ⟨(), by decide +kernel⟩

theorem F112 : 28128131 ≡ ∏ i ∈ Ico 1 40891441, i [MOD 156821579] :=
  glue (segP 156821579 6000 40507441 40891441 2398401 28128131 (by norm_num) s112.2) F111 (by norm_num) (by norm_num)

def s113 : {_u : Unit // pr 156821579 6000 40891441 28128131 = 132611913} := ⟨(), by decide +kernel⟩

theorem F113 : 132611913 ≡ ∏ i ∈ Ico 1 41275441, i [MOD 156821579] :=
  glue (segP 156821579 6000 40891441 41275441 28128131 132611913 (by norm_num) s113.2) F112 (by norm_num) (by norm_num)

def s114 : {_u : Unit // pr 156821579 6000 41275441 132611913 = 125316551} := ⟨(), by decide +kernel⟩

theorem F114 : 125316551 ≡ ∏ i ∈ Ico 1 41659441, i [MOD 156821579] :=
  glue (segP 156821579 6000 41275441 41659441 132611913 125316551 (by norm_num) s114.2) F113 (by norm_num) (by norm_num)

def s115 : {_u : Unit // pr 156821579 6000 41659441 125316551 = 51297276} := ⟨(), by decide +kernel⟩

theorem F115 : 51297276 ≡ ∏ i ∈ Ico 1 42043441, i [MOD 156821579] :=
  glue (segP 156821579 6000 41659441 42043441 125316551 51297276 (by norm_num) s115.2) F114 (by norm_num) (by norm_num)

def s116 : {_u : Unit // pr 156821579 6000 42043441 51297276 = 101024953} := ⟨(), by decide +kernel⟩

theorem F116 : 101024953 ≡ ∏ i ∈ Ico 1 42427441, i [MOD 156821579] :=
  glue (segP 156821579 6000 42043441 42427441 51297276 101024953 (by norm_num) s116.2) F115 (by norm_num) (by norm_num)

def s117 : {_u : Unit // pr 156821579 6000 42427441 101024953 = 117825672} := ⟨(), by decide +kernel⟩

theorem F117 : 117825672 ≡ ∏ i ∈ Ico 1 42811441, i [MOD 156821579] :=
  glue (segP 156821579 6000 42427441 42811441 101024953 117825672 (by norm_num) s117.2) F116 (by norm_num) (by norm_num)

def s118 : {_u : Unit // pr 156821579 6000 42811441 117825672 = 155935521} := ⟨(), by decide +kernel⟩

theorem F118 : 155935521 ≡ ∏ i ∈ Ico 1 43195441, i [MOD 156821579] :=
  glue (segP 156821579 6000 42811441 43195441 117825672 155935521 (by norm_num) s118.2) F117 (by norm_num) (by norm_num)

def s119 : {_u : Unit // pr 156821579 6000 43195441 155935521 = 87936058} := ⟨(), by decide +kernel⟩

theorem F119 : 87936058 ≡ ∏ i ∈ Ico 1 43579441, i [MOD 156821579] :=
  glue (segP 156821579 6000 43195441 43579441 155935521 87936058 (by norm_num) s119.2) F118 (by norm_num) (by norm_num)

def s120 : {_u : Unit // pr 156821579 6000 43579441 87936058 = 87243297} := ⟨(), by decide +kernel⟩

theorem F120 : 87243297 ≡ ∏ i ∈ Ico 1 43963441, i [MOD 156821579] :=
  glue (segP 156821579 6000 43579441 43963441 87936058 87243297 (by norm_num) s120.2) F119 (by norm_num) (by norm_num)

def s121 : {_u : Unit // pr 156821579 6000 43963441 87243297 = 110645344} := ⟨(), by decide +kernel⟩

theorem F121 : 110645344 ≡ ∏ i ∈ Ico 1 44347441, i [MOD 156821579] :=
  glue (segP 156821579 6000 43963441 44347441 87243297 110645344 (by norm_num) s121.2) F120 (by norm_num) (by norm_num)

def s122 : {_u : Unit // pr 156821579 6000 44347441 110645344 = 114262584} := ⟨(), by decide +kernel⟩

theorem F122 : 114262584 ≡ ∏ i ∈ Ico 1 44731441, i [MOD 156821579] :=
  glue (segP 156821579 6000 44347441 44731441 110645344 114262584 (by norm_num) s122.2) F121 (by norm_num) (by norm_num)

def s123 : {_u : Unit // pr 156821579 6000 44731441 114262584 = 64212446} := ⟨(), by decide +kernel⟩

theorem F123 : 64212446 ≡ ∏ i ∈ Ico 1 45115441, i [MOD 156821579] :=
  glue (segP 156821579 6000 44731441 45115441 114262584 64212446 (by norm_num) s123.2) F122 (by norm_num) (by norm_num)

def s124 : {_u : Unit // pr 156821579 6000 45115441 64212446 = 98881964} := ⟨(), by decide +kernel⟩

theorem F124 : 98881964 ≡ ∏ i ∈ Ico 1 45499441, i [MOD 156821579] :=
  glue (segP 156821579 6000 45115441 45499441 64212446 98881964 (by norm_num) s124.2) F123 (by norm_num) (by norm_num)

def s125 : {_u : Unit // pr 156821579 6000 45499441 98881964 = 139579998} := ⟨(), by decide +kernel⟩

theorem F125 : 139579998 ≡ ∏ i ∈ Ico 1 45883441, i [MOD 156821579] :=
  glue (segP 156821579 6000 45499441 45883441 98881964 139579998 (by norm_num) s125.2) F124 (by norm_num) (by norm_num)

def s126 : {_u : Unit // pr 156821579 6000 45883441 139579998 = 78039353} := ⟨(), by decide +kernel⟩

theorem F126 : 78039353 ≡ ∏ i ∈ Ico 1 46267441, i [MOD 156821579] :=
  glue (segP 156821579 6000 45883441 46267441 139579998 78039353 (by norm_num) s126.2) F125 (by norm_num) (by norm_num)

def s127 : {_u : Unit // pr 156821579 6000 46267441 78039353 = 103686778} := ⟨(), by decide +kernel⟩

theorem F127 : 103686778 ≡ ∏ i ∈ Ico 1 46651441, i [MOD 156821579] :=
  glue (segP 156821579 6000 46267441 46651441 78039353 103686778 (by norm_num) s127.2) F126 (by norm_num) (by norm_num)

def s128 : {_u : Unit // pr 156821579 4722 46651441 103686778 = 98010715} := ⟨(), by decide +kernel⟩

theorem F128 : 98010715 ≡ ∏ i ∈ Ico 1 46953649, i [MOD 156821579] :=
  glue (segP 156821579 4722 46651441 46953649 103686778 98010715 (by norm_num) s128.2) F127 (by norm_num) (by norm_num)

def s129 : {_u : Unit // lin 156821579 13 46953649 98010715 = 1} := ⟨(), by decide +kernel⟩

theorem F129 : 1 ≡ ∏ i ∈ Ico 1 46953662, i [MOD 156821579] :=
  glue (segL 156821579 46953649 46953662 98010715 1 (by norm_num) s129.2) F128 (by norm_num) (by norm_num)

theorem X46953661 : (46953661 ! : ZMod 156821579) = ((1 : ℕ) : ZMod 156821579) := fact_of F129

def s130 : {_u : Unit // pr 156821579 5738 46953662 1 = 67434935} := ⟨(), by decide +kernel⟩

theorem F130 : 67434935 ≡ ∏ i ∈ Ico 1 47320894, i [MOD 156821579] :=
  glue (segP 156821579 5738 46953662 47320894 1 67434935 (by norm_num) s130.2) F129 (by norm_num) (by norm_num)

def s131 : {_u : Unit // lin 156821579 11 47320894 67434935 = 156821578} := ⟨(), by decide +kernel⟩

theorem F131 : 156821578 ≡ ∏ i ∈ Ico 1 47320905, i [MOD 156821579] :=
  glue (segL 156821579 47320894 47320905 67434935 156821578 (by norm_num) s131.2) F130 (by norm_num) (by norm_num)

theorem X47320904 : (47320904 ! : ZMod 156821579) = ((156821578 : ℕ) : ZMod 156821579) := fact_of F131

def s132 : {_u : Unit // pr 156821579 6000 47320905 156821578 = 35896103} := ⟨(), by decide +kernel⟩

theorem F132 : 35896103 ≡ ∏ i ∈ Ico 1 47704905, i [MOD 156821579] :=
  glue (segP 156821579 6000 47320905 47704905 156821578 35896103 (by norm_num) s132.2) F131 (by norm_num) (by norm_num)

def s133 : {_u : Unit // pr 156821579 6000 47704905 35896103 = 4429509} := ⟨(), by decide +kernel⟩

theorem F133 : 4429509 ≡ ∏ i ∈ Ico 1 48088905, i [MOD 156821579] :=
  glue (segP 156821579 6000 47704905 48088905 35896103 4429509 (by norm_num) s133.2) F132 (by norm_num) (by norm_num)

def s134 : {_u : Unit // pr 156821579 6000 48088905 4429509 = 43810564} := ⟨(), by decide +kernel⟩

theorem F134 : 43810564 ≡ ∏ i ∈ Ico 1 48472905, i [MOD 156821579] :=
  glue (segP 156821579 6000 48088905 48472905 4429509 43810564 (by norm_num) s134.2) F133 (by norm_num) (by norm_num)

def s135 : {_u : Unit // pr 156821579 6000 48472905 43810564 = 156068936} := ⟨(), by decide +kernel⟩

theorem F135 : 156068936 ≡ ∏ i ∈ Ico 1 48856905, i [MOD 156821579] :=
  glue (segP 156821579 6000 48472905 48856905 43810564 156068936 (by norm_num) s135.2) F134 (by norm_num) (by norm_num)

def s136 : {_u : Unit // pr 156821579 6000 48856905 156068936 = 4286400} := ⟨(), by decide +kernel⟩

theorem F136 : 4286400 ≡ ∏ i ∈ Ico 1 49240905, i [MOD 156821579] :=
  glue (segP 156821579 6000 48856905 49240905 156068936 4286400 (by norm_num) s136.2) F135 (by norm_num) (by norm_num)

def s137 : {_u : Unit // pr 156821579 6000 49240905 4286400 = 156129012} := ⟨(), by decide +kernel⟩

theorem F137 : 156129012 ≡ ∏ i ∈ Ico 1 49624905, i [MOD 156821579] :=
  glue (segP 156821579 6000 49240905 49624905 4286400 156129012 (by norm_num) s137.2) F136 (by norm_num) (by norm_num)

def s138 : {_u : Unit // pr 156821579 6000 49624905 156129012 = 131544749} := ⟨(), by decide +kernel⟩

theorem F138 : 131544749 ≡ ∏ i ∈ Ico 1 50008905, i [MOD 156821579] :=
  glue (segP 156821579 6000 49624905 50008905 156129012 131544749 (by norm_num) s138.2) F137 (by norm_num) (by norm_num)

def s139 : {_u : Unit // pr 156821579 6000 50008905 131544749 = 122339424} := ⟨(), by decide +kernel⟩

theorem F139 : 122339424 ≡ ∏ i ∈ Ico 1 50392905, i [MOD 156821579] :=
  glue (segP 156821579 6000 50008905 50392905 131544749 122339424 (by norm_num) s139.2) F138 (by norm_num) (by norm_num)

def s140 : {_u : Unit // pr 156821579 6000 50392905 122339424 = 67094550} := ⟨(), by decide +kernel⟩

theorem F140 : 67094550 ≡ ∏ i ∈ Ico 1 50776905, i [MOD 156821579] :=
  glue (segP 156821579 6000 50392905 50776905 122339424 67094550 (by norm_num) s140.2) F139 (by norm_num) (by norm_num)

def s141 : {_u : Unit // pr 156821579 6000 50776905 67094550 = 54198391} := ⟨(), by decide +kernel⟩

theorem F141 : 54198391 ≡ ∏ i ∈ Ico 1 51160905, i [MOD 156821579] :=
  glue (segP 156821579 6000 50776905 51160905 67094550 54198391 (by norm_num) s141.2) F140 (by norm_num) (by norm_num)

def s142 : {_u : Unit // pr 156821579 6000 51160905 54198391 = 96293169} := ⟨(), by decide +kernel⟩

theorem F142 : 96293169 ≡ ∏ i ∈ Ico 1 51544905, i [MOD 156821579] :=
  glue (segP 156821579 6000 51160905 51544905 54198391 96293169 (by norm_num) s142.2) F141 (by norm_num) (by norm_num)

def s143 : {_u : Unit // pr 156821579 6000 51544905 96293169 = 124886411} := ⟨(), by decide +kernel⟩

theorem F143 : 124886411 ≡ ∏ i ∈ Ico 1 51928905, i [MOD 156821579] :=
  glue (segP 156821579 6000 51544905 51928905 96293169 124886411 (by norm_num) s143.2) F142 (by norm_num) (by norm_num)

def s144 : {_u : Unit // pr 156821579 6000 51928905 124886411 = 26883110} := ⟨(), by decide +kernel⟩

theorem F144 : 26883110 ≡ ∏ i ∈ Ico 1 52312905, i [MOD 156821579] :=
  glue (segP 156821579 6000 51928905 52312905 124886411 26883110 (by norm_num) s144.2) F143 (by norm_num) (by norm_num)

def s145 : {_u : Unit // pr 156821579 6000 52312905 26883110 = 147465734} := ⟨(), by decide +kernel⟩

theorem F145 : 147465734 ≡ ∏ i ∈ Ico 1 52696905, i [MOD 156821579] :=
  glue (segP 156821579 6000 52312905 52696905 26883110 147465734 (by norm_num) s145.2) F144 (by norm_num) (by norm_num)

def s146 : {_u : Unit // pr 156821579 6000 52696905 147465734 = 133809788} := ⟨(), by decide +kernel⟩

theorem F146 : 133809788 ≡ ∏ i ∈ Ico 1 53080905, i [MOD 156821579] :=
  glue (segP 156821579 6000 52696905 53080905 147465734 133809788 (by norm_num) s146.2) F145 (by norm_num) (by norm_num)

def s147 : {_u : Unit // pr 156821579 6000 53080905 133809788 = 128919854} := ⟨(), by decide +kernel⟩

theorem F147 : 128919854 ≡ ∏ i ∈ Ico 1 53464905, i [MOD 156821579] :=
  glue (segP 156821579 6000 53080905 53464905 133809788 128919854 (by norm_num) s147.2) F146 (by norm_num) (by norm_num)

def s148 : {_u : Unit // pr 156821579 6000 53464905 128919854 = 16871378} := ⟨(), by decide +kernel⟩

theorem F148 : 16871378 ≡ ∏ i ∈ Ico 1 53848905, i [MOD 156821579] :=
  glue (segP 156821579 6000 53464905 53848905 128919854 16871378 (by norm_num) s148.2) F147 (by norm_num) (by norm_num)

def s149 : {_u : Unit // pr 156821579 6000 53848905 16871378 = 35101489} := ⟨(), by decide +kernel⟩

theorem F149 : 35101489 ≡ ∏ i ∈ Ico 1 54232905, i [MOD 156821579] :=
  glue (segP 156821579 6000 53848905 54232905 16871378 35101489 (by norm_num) s149.2) F148 (by norm_num) (by norm_num)

def s150 : {_u : Unit // pr 156821579 6000 54232905 35101489 = 43083104} := ⟨(), by decide +kernel⟩

theorem F150 : 43083104 ≡ ∏ i ∈ Ico 1 54616905, i [MOD 156821579] :=
  glue (segP 156821579 6000 54232905 54616905 35101489 43083104 (by norm_num) s150.2) F149 (by norm_num) (by norm_num)

def s151 : {_u : Unit // pr 156821579 6000 54616905 43083104 = 45020429} := ⟨(), by decide +kernel⟩

theorem F151 : 45020429 ≡ ∏ i ∈ Ico 1 55000905, i [MOD 156821579] :=
  glue (segP 156821579 6000 54616905 55000905 43083104 45020429 (by norm_num) s151.2) F150 (by norm_num) (by norm_num)

def s152 : {_u : Unit // pr 156821579 3740 55000905 45020429 = 1396628} := ⟨(), by decide +kernel⟩

theorem F152 : 1396628 ≡ ∏ i ∈ Ico 1 55240265, i [MOD 156821579] :=
  glue (segP 156821579 3740 55000905 55240265 45020429 1396628 (by norm_num) s152.2) F151 (by norm_num) (by norm_num)

def s153 : {_u : Unit // lin 156821579 1 55240265 1396628 = 1} := ⟨(), by decide +kernel⟩

theorem F153 : 1 ≡ ∏ i ∈ Ico 1 55240266, i [MOD 156821579] :=
  glue (segL 156821579 55240265 55240266 1396628 1 (by norm_num) s153.2) F152 (by norm_num) (by norm_num)

theorem X55240265 : (55240265 ! : ZMod 156821579) = ((1 : ℕ) : ZMod 156821579) := fact_of F153

def s154 : {_u : Unit // pr 156821579 6000 55240266 1 = 132766092} := ⟨(), by decide +kernel⟩

theorem F154 : 132766092 ≡ ∏ i ∈ Ico 1 55624266, i [MOD 156821579] :=
  glue (segP 156821579 6000 55240266 55624266 1 132766092 (by norm_num) s154.2) F153 (by norm_num) (by norm_num)

def s155 : {_u : Unit // pr 156821579 6000 55624266 132766092 = 61967153} := ⟨(), by decide +kernel⟩

theorem F155 : 61967153 ≡ ∏ i ∈ Ico 1 56008266, i [MOD 156821579] :=
  glue (segP 156821579 6000 55624266 56008266 132766092 61967153 (by norm_num) s155.2) F154 (by norm_num) (by norm_num)

def s156 : {_u : Unit // pr 156821579 6000 56008266 61967153 = 33114992} := ⟨(), by decide +kernel⟩

theorem F156 : 33114992 ≡ ∏ i ∈ Ico 1 56392266, i [MOD 156821579] :=
  glue (segP 156821579 6000 56008266 56392266 61967153 33114992 (by norm_num) s156.2) F155 (by norm_num) (by norm_num)

def s157 : {_u : Unit // pr 156821579 6000 56392266 33114992 = 58037433} := ⟨(), by decide +kernel⟩

theorem F157 : 58037433 ≡ ∏ i ∈ Ico 1 56776266, i [MOD 156821579] :=
  glue (segP 156821579 6000 56392266 56776266 33114992 58037433 (by norm_num) s157.2) F156 (by norm_num) (by norm_num)

def s158 : {_u : Unit // pr 156821579 6000 56776266 58037433 = 61742679} := ⟨(), by decide +kernel⟩

theorem F158 : 61742679 ≡ ∏ i ∈ Ico 1 57160266, i [MOD 156821579] :=
  glue (segP 156821579 6000 56776266 57160266 58037433 61742679 (by norm_num) s158.2) F157 (by norm_num) (by norm_num)

def s159 : {_u : Unit // pr 156821579 6000 57160266 61742679 = 90280321} := ⟨(), by decide +kernel⟩

theorem F159 : 90280321 ≡ ∏ i ∈ Ico 1 57544266, i [MOD 156821579] :=
  glue (segP 156821579 6000 57160266 57544266 61742679 90280321 (by norm_num) s159.2) F158 (by norm_num) (by norm_num)

def s160 : {_u : Unit // pr 156821579 6000 57544266 90280321 = 70536540} := ⟨(), by decide +kernel⟩

theorem F160 : 70536540 ≡ ∏ i ∈ Ico 1 57928266, i [MOD 156821579] :=
  glue (segP 156821579 6000 57544266 57928266 90280321 70536540 (by norm_num) s160.2) F159 (by norm_num) (by norm_num)

def s161 : {_u : Unit // pr 156821579 6000 57928266 70536540 = 88522680} := ⟨(), by decide +kernel⟩

theorem F161 : 88522680 ≡ ∏ i ∈ Ico 1 58312266, i [MOD 156821579] :=
  glue (segP 156821579 6000 57928266 58312266 70536540 88522680 (by norm_num) s161.2) F160 (by norm_num) (by norm_num)

def s162 : {_u : Unit // pr 156821579 6000 58312266 88522680 = 64518362} := ⟨(), by decide +kernel⟩

theorem F162 : 64518362 ≡ ∏ i ∈ Ico 1 58696266, i [MOD 156821579] :=
  glue (segP 156821579 6000 58312266 58696266 88522680 64518362 (by norm_num) s162.2) F161 (by norm_num) (by norm_num)

def s163 : {_u : Unit // pr 156821579 6000 58696266 64518362 = 152458210} := ⟨(), by decide +kernel⟩

theorem F163 : 152458210 ≡ ∏ i ∈ Ico 1 59080266, i [MOD 156821579] :=
  glue (segP 156821579 6000 58696266 59080266 64518362 152458210 (by norm_num) s163.2) F162 (by norm_num) (by norm_num)

def s164 : {_u : Unit // pr 156821579 6000 59080266 152458210 = 107924020} := ⟨(), by decide +kernel⟩

theorem F164 : 107924020 ≡ ∏ i ∈ Ico 1 59464266, i [MOD 156821579] :=
  glue (segP 156821579 6000 59080266 59464266 152458210 107924020 (by norm_num) s164.2) F163 (by norm_num) (by norm_num)

def s165 : {_u : Unit // pr 156821579 6000 59464266 107924020 = 57487877} := ⟨(), by decide +kernel⟩

theorem F165 : 57487877 ≡ ∏ i ∈ Ico 1 59848266, i [MOD 156821579] :=
  glue (segP 156821579 6000 59464266 59848266 107924020 57487877 (by norm_num) s165.2) F164 (by norm_num) (by norm_num)

def s166 : {_u : Unit // pr 156821579 6000 59848266 57487877 = 77205420} := ⟨(), by decide +kernel⟩

theorem F166 : 77205420 ≡ ∏ i ∈ Ico 1 60232266, i [MOD 156821579] :=
  glue (segP 156821579 6000 59848266 60232266 57487877 77205420 (by norm_num) s166.2) F165 (by norm_num) (by norm_num)

def s167 : {_u : Unit // pr 156821579 6000 60232266 77205420 = 93347739} := ⟨(), by decide +kernel⟩

theorem F167 : 93347739 ≡ ∏ i ∈ Ico 1 60616266, i [MOD 156821579] :=
  glue (segP 156821579 6000 60232266 60616266 77205420 93347739 (by norm_num) s167.2) F166 (by norm_num) (by norm_num)

def s168 : {_u : Unit // pr 156821579 6000 60616266 93347739 = 151129455} := ⟨(), by decide +kernel⟩

theorem F168 : 151129455 ≡ ∏ i ∈ Ico 1 61000266, i [MOD 156821579] :=
  glue (segP 156821579 6000 60616266 61000266 93347739 151129455 (by norm_num) s168.2) F167 (by norm_num) (by norm_num)

def s169 : {_u : Unit // pr 156821579 6000 61000266 151129455 = 70757288} := ⟨(), by decide +kernel⟩

theorem F169 : 70757288 ≡ ∏ i ∈ Ico 1 61384266, i [MOD 156821579] :=
  glue (segP 156821579 6000 61000266 61384266 151129455 70757288 (by norm_num) s169.2) F168 (by norm_num) (by norm_num)

def s170 : {_u : Unit // pr 156821579 6000 61384266 70757288 = 33337695} := ⟨(), by decide +kernel⟩

theorem F170 : 33337695 ≡ ∏ i ∈ Ico 1 61768266, i [MOD 156821579] :=
  glue (segP 156821579 6000 61384266 61768266 70757288 33337695 (by norm_num) s170.2) F169 (by norm_num) (by norm_num)

def s171 : {_u : Unit // pr 156821579 6000 61768266 33337695 = 73185629} := ⟨(), by decide +kernel⟩

theorem F171 : 73185629 ≡ ∏ i ∈ Ico 1 62152266, i [MOD 156821579] :=
  glue (segP 156821579 6000 61768266 62152266 33337695 73185629 (by norm_num) s171.2) F170 (by norm_num) (by norm_num)

def s172 : {_u : Unit // pr 156821579 6000 62152266 73185629 = 120039137} := ⟨(), by decide +kernel⟩

theorem F172 : 120039137 ≡ ∏ i ∈ Ico 1 62536266, i [MOD 156821579] :=
  glue (segP 156821579 6000 62152266 62536266 73185629 120039137 (by norm_num) s172.2) F171 (by norm_num) (by norm_num)

def s173 : {_u : Unit // pr 156821579 6000 62536266 120039137 = 150517082} := ⟨(), by decide +kernel⟩

theorem F173 : 150517082 ≡ ∏ i ∈ Ico 1 62920266, i [MOD 156821579] :=
  glue (segP 156821579 6000 62536266 62920266 120039137 150517082 (by norm_num) s173.2) F172 (by norm_num) (by norm_num)

def s174 : {_u : Unit // pr 156821579 6000 62920266 150517082 = 57927366} := ⟨(), by decide +kernel⟩

theorem F174 : 57927366 ≡ ∏ i ∈ Ico 1 63304266, i [MOD 156821579] :=
  glue (segP 156821579 6000 62920266 63304266 150517082 57927366 (by norm_num) s174.2) F173 (by norm_num) (by norm_num)

def s175 : {_u : Unit // pr 156821579 1504 63304266 57927366 = 139485329} := ⟨(), by decide +kernel⟩

theorem F175 : 139485329 ≡ ∏ i ∈ Ico 1 63400522, i [MOD 156821579] :=
  glue (segP 156821579 1504 63304266 63400522 57927366 139485329 (by norm_num) s175.2) F174 (by norm_num) (by norm_num)

def s176 : {_u : Unit // lin 156821579 48 63400522 139485329 = 1} := ⟨(), by decide +kernel⟩

theorem F176 : 1 ≡ ∏ i ∈ Ico 1 63400570, i [MOD 156821579] :=
  glue (segL 156821579 63400522 63400570 139485329 1 (by norm_num) s176.2) F175 (by norm_num) (by norm_num)

theorem X63400569 : (63400569 ! : ZMod 156821579) = ((1 : ℕ) : ZMod 156821579) := fact_of F176

def s177 : {_u : Unit // pr 156821579 6000 63400570 1 = 154397533} := ⟨(), by decide +kernel⟩

theorem F177 : 154397533 ≡ ∏ i ∈ Ico 1 63784570, i [MOD 156821579] :=
  glue (segP 156821579 6000 63400570 63784570 1 154397533 (by norm_num) s177.2) F176 (by norm_num) (by norm_num)

def s178 : {_u : Unit // pr 156821579 6000 63784570 154397533 = 79034036} := ⟨(), by decide +kernel⟩

theorem F178 : 79034036 ≡ ∏ i ∈ Ico 1 64168570, i [MOD 156821579] :=
  glue (segP 156821579 6000 63784570 64168570 154397533 79034036 (by norm_num) s178.2) F177 (by norm_num) (by norm_num)

def s179 : {_u : Unit // pr 156821579 6000 64168570 79034036 = 73615832} := ⟨(), by decide +kernel⟩

theorem F179 : 73615832 ≡ ∏ i ∈ Ico 1 64552570, i [MOD 156821579] :=
  glue (segP 156821579 6000 64168570 64552570 79034036 73615832 (by norm_num) s179.2) F178 (by norm_num) (by norm_num)

def s180 : {_u : Unit // pr 156821579 6000 64552570 73615832 = 32058900} := ⟨(), by decide +kernel⟩

theorem F180 : 32058900 ≡ ∏ i ∈ Ico 1 64936570, i [MOD 156821579] :=
  glue (segP 156821579 6000 64552570 64936570 73615832 32058900 (by norm_num) s180.2) F179 (by norm_num) (by norm_num)

def s181 : {_u : Unit // pr 156821579 6000 64936570 32058900 = 84720688} := ⟨(), by decide +kernel⟩

theorem F181 : 84720688 ≡ ∏ i ∈ Ico 1 65320570, i [MOD 156821579] :=
  glue (segP 156821579 6000 64936570 65320570 32058900 84720688 (by norm_num) s181.2) F180 (by norm_num) (by norm_num)

def s182 : {_u : Unit // pr 156821579 1940 65320570 84720688 = 10084348} := ⟨(), by decide +kernel⟩

theorem F182 : 10084348 ≡ ∏ i ∈ Ico 1 65444730, i [MOD 156821579] :=
  glue (segP 156821579 1940 65320570 65444730 84720688 10084348 (by norm_num) s182.2) F181 (by norm_num) (by norm_num)

def s183 : {_u : Unit // lin 156821579 16 65444730 10084348 = 1} := ⟨(), by decide +kernel⟩

theorem F183 : 1 ≡ ∏ i ∈ Ico 1 65444746, i [MOD 156821579] :=
  glue (segL 156821579 65444730 65444746 10084348 1 (by norm_num) s183.2) F182 (by norm_num) (by norm_num)

theorem X65444745 : (65444745 ! : ZMod 156821579) = ((1 : ℕ) : ZMod 156821579) := fact_of F183

theorem M0 : (0 ! : ZMod 156821579) = 1 := by
  simp

theorem M1 : (1 ! : ZMod 156821579) = 1 := by
  simp

theorem M2 : (15378389 ! : ZMod 156821579) = 1 := by
  rw [X15378389, Nat.cast_one]

theorem M3 : (38971440 ! : ZMod 156821579) = 1 := by
  rw [X38971440, Nat.cast_one]

theorem M4 : (46953661 ! : ZMod 156821579) = 1 := by
  rw [X46953661, Nat.cast_one]

theorem M5 : (55240265 ! : ZMod 156821579) = 1 := by
  rw [X55240265, Nat.cast_one]

theorem M6 : (63400569 ! : ZMod 156821579) = 1 := by
  rw [X63400569, Nat.cast_one]

theorem M7 : (65444745 ! : ZMod 156821579) = 1 := by
  rw [X65444745, Nat.cast_one]

theorem M8 : (91376833 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 91376833 = 65444745 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := 1) ?_ ?_
  · rw [hk]; rw [X65444745, Nat.cast_one]
  · rw [hk]; norm_num

theorem M9 : (93421009 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 93421009 = 63400569 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := 1) ?_ ?_
  · rw [hk]; rw [X63400569, Nat.cast_one]
  · rw [hk]; norm_num

theorem M10 : (101581313 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 101581313 = 55240265 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := 1) ?_ ?_
  · rw [hk]; rw [X55240265, Nat.cast_one]
  · rw [hk]; norm_num

theorem M11 : (109500674 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 109500674 = 47320904 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := -1) ?_ ?_
  · rw [hk]; exact neg_one_of_modEq (by norm_num) X47320904 rfl
  · rw [hk]; norm_num

theorem M12 : (109867917 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 109867917 = 46953661 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := 1) ?_ ?_
  · rw [hk]; rw [X46953661, Nat.cast_one]
  · rw [hk]; norm_num

theorem M13 : (122643784 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 122643784 = 34177794 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := -1) ?_ ?_
  · rw [hk]; exact neg_one_of_modEq (by norm_num) X34177794 rfl
  · rw [hk]; norm_num

theorem M14 : (141443189 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 141443189 = 15378389 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := 1) ?_ ?_
  · rw [hk]; rw [X15378389, Nat.cast_one]
  · rw [hk]; norm_num

theorem M15 : (155774636 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 155774636 = 1046942 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := -1) ?_ ?_
  · rw [hk]; exact neg_one_of_modEq (by norm_num) X1046942 rfl
  · rw [hk]; norm_num

theorem M16 : (156821577 ! : ZMod 156821579) = 1 := by
  have hk : 156821579 - 1 - 156821577 = 1 := by norm_num
  refine one_of_reflect prime_P (by norm_num) (s := 1) ?_ ?_
  · rw [hk]; simp
  · rw [hk]; norm_num

theorem I0 : (∏ n ∈ Ico 1 2, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M0 M1

theorem I1 : (∏ n ∈ Ico 2 15378390, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M1 M2

theorem I2 : (∏ n ∈ Ico 15378390 38971441, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M2 M3

theorem I3 : (∏ n ∈ Ico 38971441 46953662, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M3 M4

theorem I4 : (∏ n ∈ Ico 46953662 55240266, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M4 M5

theorem I5 : (∏ n ∈ Ico 55240266 63400570, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M5 M6

theorem I6 : (∏ n ∈ Ico 63400570 65444746, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M6 M7

theorem I7 : (∏ n ∈ Ico 65444746 91376834, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M7 M8

theorem I8 : (∏ n ∈ Ico 91376834 93421010, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M8 M9

theorem I9 : (∏ n ∈ Ico 93421010 101581314, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M9 M10

theorem I10 : (∏ n ∈ Ico 101581314 109500675, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M10 M11

theorem I11 : (∏ n ∈ Ico 109500675 109867918, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M11 M12

theorem I12 : (∏ n ∈ Ico 109867918 122643785, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M12 M13

theorem I13 : (∏ n ∈ Ico 122643785 141443190, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M13 M14

theorem I14 : (∏ n ∈ Ico 141443190 155774637, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M14 M15

theorem I15 : (∏ n ∈ Ico 155774637 156821578, n) ≡ 1 [MOD 156821579] :=
  interval_one (by norm_num) M15 M16

end OMA.E1056K16

set_option maxRecDepth 100000 in
open OMA.E1056K16 in
theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨156821579, prime_P, ![1, 2, 15378390, 38971441, 46953662, 55240266, 63400570, 65444746, 91376834, 93421010, 101581314, 109500675, 109867918, 122643785, 141443190, 155774637, 156821578], by decide +kernel, ?_⟩
  intro i
  fin_cases i
  exacts [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14, I15]
