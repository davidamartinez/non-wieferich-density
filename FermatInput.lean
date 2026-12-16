/- Adapted from Henrik Bachmann, NonWolstenholme/Wieferich/Fermat.lean,
https://github.com/henrik3141/NonWolstenholmeWieferichLean (Apache-2.0, see LICENSE).
Changed imports and namespace, inlined IsWief, retained only through fq_third. -/
module
public import SquareAudit
public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.GCongr
@[expose] public section

open Finset

namespace Blocks
def IsWief (p : ℕ) : Prop := p ^ 2 ∣ 2 ^ (p - 1) - 1

section FermatAux

/-- `H_n = ∑_{i=1}^n 1/i` in a field. -/
def fqH {F : Type*} [Field F] (n : ℕ) : F := ∑ i ∈ Ioc 0 n, (i : F)⁻¹

theorem fqH_succ {F : Type*} [Field F] (n : ℕ) :
    (fqH (n + 1) : F) = fqH n + ((n + 1 : ℕ) : F)⁻¹ := by
  unfold fqH
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem fq_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ i ∈ range (m + 1), f i = f 0 + ∑ i ∈ Ioc 0 m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le m), add_assoc]

/-- The exact identity `∑_{n=1}^m (½(1/(2n+1)+1/(2n-1)) - 1/(2n)) = A_m / 2`. -/
theorem fq_L {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, ((2 : F)⁻¹ * (((2 * n + 1 : ℕ) : F)⁻¹ + ((2 * n - 1 : ℕ) : F)⁻¹)
        - ((2 * n : ℕ) : F)⁻¹))
      = (2 : F)⁻¹ * (2 * (fqH (2 * m) - fqH m) + ((2 * m + 1 : ℕ) : F)⁻¹ - 1) := by
  have hs : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  induction m with
  | zero => simp [fqH]
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      fqH_succ, fqH_succ, fqH_succ, show 2 * m + 1 + 1 - 1 = 2 * m + 1 by omega]
    have e : ((2 * m + 1 + 1 : ℕ) : F) = 2 * ((m + 1 : ℕ) : F) := by push_cast; ring
    have e' : ((2 * m + 1 + 1 + 1 : ℕ) : F) = ((2 * (m + 1) + 1 : ℕ) : F) := by push_cast; ring
    rw [e, e', mul_inv]
    linear_combination (-(2 : F)⁻¹ * ((m + 1 : ℕ) : F)⁻¹) * hs

/-- `∑_{j=1}^h (-1)^{j-1}/j = H_h - H_{⌊h/2⌋}`. -/
theorem fq_alt {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h : ℕ) :
    ∑ j ∈ Ioc 0 h, (-1 : F) ^ (j - 1) * (j : F)⁻¹ = fqH h - fqH (h / 2) := by
  have hs : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  induction h with
  | zero => simp [fqH]
  | succ h ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le h), ih, fqH_succ, Nat.add_sub_cancel]
    rcases Nat.even_or_odd' h with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = 2 * k / 2 by omega, Even.neg_one_pow ⟨k, by ring⟩]
      ring
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, fqH_succ k,
        Odd.neg_one_pow ⟨k, rfl⟩]
      have e : ((2 * k + 1 + 1 : ℕ) : F) = 2 * ((k + 1 : ℕ) : F) := by push_cast; ring
      rw [e, mul_inv]
      linear_combination (-((k + 1 : ℕ) : F)⁻¹) * hs

theorem fq_natCast_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (hn : n < p) :
    ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hn

/-- `binom(p-1, k) ≡ (-1)^k (mod p)` for `k < p`. -/
theorem fq_choose_pred (p : ℕ) [Fact p.Prime] :
    ∀ k, k < p → ((Nat.choose (p - 1) k : ℕ) : ZMod p) = (-1) ^ k := by
  have hp := (Fact.out : p.Prime)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : Nat.choose p (k + 1) = Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) := by
      have := Nat.choose_succ_succ' (p - 1) k
      rwa [Nat.sub_add_cancel hp.one_lt.le] at this
    have h2 : ((Nat.choose p (k + 1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_self (Nat.succ_ne_zero k) hk
    rw [h1, Nat.cast_add, ih (by omega)] at h2
    rw [pow_succ]
    linear_combination h2

/-- `binom(p, j)/p ≡ (-1)^{j-1}/j (mod p)` for `0 < j < p`. -/
theorem fq_quot (p : ℕ) [Fact p.Prime] (j : ℕ) (hj0 : 0 < j) (hjp : j < p) :
    ((Nat.choose p j / p : ℕ) : ZMod p) = (-1) ^ (j - 1) * (j : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hd : p ∣ Nat.choose p j := hp.dvd_choose_self hj0.ne' hjp
  have hpc : Nat.choose p j = p * (Nat.choose p j / p) := (Nat.mul_div_cancel' hd).symm
  have key : Nat.choose (p - 1) (j - 1) = (Nat.choose p j / p) * j := by
    have := Nat.add_one_mul_choose_eq (p - 1) (j - 1)
    rw [Nat.sub_add_cancel hp.one_lt.le, Nat.sub_add_cancel hj0, hpc, mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hjne : (j : ZMod p) ≠ 0 := fq_natCast_ne_zero p j hj0 hjp
  have := fq_choose_pred p (j - 1) (by omega)
  rw [key, Nat.cast_mul] at this
  rw [← this, mul_inv_cancel_right₀ hjne]

/-- If `p^2` divides `∑_{i∈s} binom(p, k i)`, then `∑_{i∈s} (-1)^{k i - 1}/(k i) ≡ 0 (mod p)`. -/
theorem fq_T (p : ℕ) [Fact p.Prime] (k : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < k * i ∧ k * i < p)
    (hdvd : p ^ 2 ∣ ∑ i ∈ s, Nat.choose p (k * i)) :
    ∑ i ∈ s, (-1 : ZMod p) ^ (k * i - 1) * ((k * i : ℕ) : ZMod p)⁻¹ = 0 := by
  have hp := (Fact.out : p.Prime)
  have h1 : ∑ i ∈ s, Nat.choose p (k * i) = p * ∑ i ∈ s, (Nat.choose p (k * i) / p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Nat.mul_div_cancel' (hp.dvd_choose_self (hs i hi).1.ne' (hs i hi).2)).symm
  rw [h1, pow_two] at hdvd
  have h2 : p ∣ ∑ i ∈ s, (Nat.choose p (k * i) / p) := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
  have h3 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  rw [Nat.cast_sum] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fq_quot p (k * i) (hs i hi).1 (hs i hi).2]

/-- `3 ∑_{i ≤ n/3} binom(n, 3i) = 2^n + 1` for `n ≡ ±1 (mod 6)`. -/
theorem fq_three_filter (n : ℕ) (hn : n % 6 = 1 ∨ n % 6 = 5) :
    3 * ∑ i ∈ range (n / 3 + 1), Nat.choose n (3 * i) = 2 ^ n + 1 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have h0 : 1 + ω + ω ^ 2 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hz : ∀ j : ℕ, (1 + ω ^ j + (ω ^ 2) ^ j) = if j % 3 = 0 then 3 else 0 := by
    intro j
    have hj : ω ^ j = ω ^ (j % 3) := by
      conv_lhs => rw [← Nat.mod_add_div j 3, pow_add, pow_mul, h3, one_pow, mul_one]
    rw [← pow_mul, mul_comm 2 j, pow_mul, hj]
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
    · rw [h]; norm_num
    · rw [h, ite_eq_right (by norm_num)]; linear_combination h0
    · rw [h, ite_eq_right (by norm_num)]; linear_combination h0 + ω * h3
  have hfil : (Finset.range (n + 1)).filter (fun j => j % 3 = 0) =
      (Finset.range (n / 3 + 1)).image (fun i => 3 * i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨j / 3, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have key : ((3 * ∑ i ∈ range (n / 3 + 1), Nat.choose n (3 * i) : ℕ) : ℂ) =
      (1 + 1) ^ n + (ω + 1) ^ n + (ω ^ 2 + 1) ^ n := by
    rw [add_pow, add_pow, add_pow, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have : ∀ j ∈ range (n + 1), (1 : ℂ) ^ j * 1 ^ (n - j) * (n.choose j : ℂ)
        + ω ^ j * 1 ^ (n - j) * (n.choose j : ℂ) + (ω ^ 2) ^ j * 1 ^ (n - j) * (n.choose j : ℂ)
        = if j % 3 = 0 then 3 * (n.choose j : ℂ) else 0 := by
      intro j _
      have := hz j
      split_ifs at this ⊢ with hj
      · simp only [one_pow, mul_one]; linear_combination (n.choose j : ℂ) * this
      · simp only [one_pow, mul_one]; linear_combination (n.choose j : ℂ) * this
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, hfil,
      Finset.sum_image (fun a _ b _ h => by simpa using h)]
    push_cast
    rw [Finset.mul_sum]
  have e1 : ω + 1 = -ω ^ 2 := by linear_combination h0
  have e2 : ω ^ 2 + 1 = -ω := by linear_combination h0
  have h6a : (ω + 1) ^ 6 = 1 := by
    rw [e1, show (-ω ^ 2) ^ 6 = (ω ^ 3) ^ 4 by ring, h3, one_pow]
  have h6b : (ω ^ 2 + 1) ^ 6 = 1 := by
    rw [e2, show (-ω) ^ 6 = (ω ^ 3) ^ 2 by ring, h3, one_pow]
  have hsum : (ω + 1) ^ n + (ω ^ 2 + 1) ^ n = 1 := by
    rcases hn with h | h
    · rw [show n = 6 * (n / 6) + 1 by omega, pow_add, pow_add, pow_mul, pow_mul, h6a, h6b]
      simp only [one_pow, one_mul, pow_one]
      linear_combination h0
    · rw [show n = 6 * (n / 6) + 5 by omega, pow_add, pow_add, pow_mul, pow_mul, h6a, h6b]
      simp only [one_pow, one_mul]
      rw [e1, e2]
      linear_combination (-1 : ℂ) * h0 + (-ω * (ω ^ 6 + ω ^ 3 + 1) - ω ^ 2) * h3
  rw [add_assoc, hsum] at key
  norm_num at key
  exact_mod_cast key

/-- `H_{⌊p/2⌋} ≡ H_{⌊p/4⌋} (mod p)` at a Wieferich prime. -/
theorem fq_half (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hW : IsWief p) :
    (fqH (p / 2) : ZMod p) = fqH (p / 4) := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have hsum : ∑ i ∈ Ioc 0 (p / 2), Nat.choose p (1 * i) = 2 ^ (p - 1) - 1 := by
    have := Nat.sum_range_choose_halfway (p / 2)
    rw [show 2 * (p / 2) + 1 = p by omega, fq_range_eq, Nat.choose_zero_right] at this
    have e : (4 : ℕ) ^ (p / 2) = 2 ^ (p - 1) := by
      rw [show p - 1 = 2 * (p / 2) by omega, pow_mul]; norm_num
    simp only [one_mul]
    omega
  have hT := fq_T p 1 (Ioc 0 (p / 2)) (fun i hi => by
    simp only [Finset.mem_Ioc] at hi; omega) (by rw [hsum]; exact hW)
  simp only [one_mul] at hT
  rw [fq_alt h2, Nat.div_div_eq_div_mul] at hT
  exact sub_eq_zero.mp hT

/-- `H_{⌊p/3⌋} ≡ H_{⌊p/6⌋} (mod p)` at a Wieferich prime. -/
theorem fq_third (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hW : IsWief p) :
    (fqH (p / 3) : ZMod p) = fqH (p / 6) := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have h2F : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have h3F : (3 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 3 (by norm_num) (by omega)
    exact_mod_cast this
  have hf := fq_three_filter p h6
  rw [fq_range_eq, mul_zero, Nat.choose_zero_right] at hf
  set S := ∑ i ∈ Ioc 0 (p / 3), Nat.choose p (3 * i) with hS
  have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3S : 3 * S = 2 * (2 ^ (p - 1) - 1) := by
    rw [hpow] at hf
    omega
  have hdvd3 : p ^ 2 ∣ 3 * S := by
    rw [h3S]; exact Dvd.dvd.mul_left hW 2
  have hcop : Nat.Coprime (p ^ 2) 3 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  have hdvd : p ^ 2 ∣ S := hcop.dvd_of_dvd_mul_left hdvd3
  have hT := fq_T p 3 (Ioc 0 (p / 3)) (fun i hi => by
    simp only [Finset.mem_Ioc] at hi; omega) hdvd
  have hterm : ∀ i ∈ Ioc 0 (p / 3), (-1 : ZMod p) ^ (3 * i - 1) * ((3 * i : ℕ) : ZMod p)⁻¹ =
      (3 : ZMod p)⁻¹ * ((-1 : ZMod p) ^ (i - 1) * (i : ZMod p)⁻¹) := by
    intro i hi
    simp only [Finset.mem_Ioc] at hi
    rw [show 3 * i - 1 = (i - 1) + 2 * i by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
    push_cast
    rw [mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, fq_alt h2F, Nat.div_div_eq_div_mul] at hT
  exact sub_eq_zero.mp ((mul_eq_zero.mp hT).resolve_left (inv_ne_zero h3F))


end FermatAux
end Blocks
