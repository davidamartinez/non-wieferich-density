module
public import Weights
public import Size
public import Mathlib.RingTheory.Coprime.Lemmas
@[expose] public section
noncomputable section
namespace Blocks
open Finset Real Filter Topology Chebyshev SquareAudit
open Nat (primesLE)
open scoped Classical
def dim (q : ℕ) := q/4-q/6
def qualifies (p : ℕ) : Prop := 2 < p ∧ ¬ IsWief p
def N (q : ℕ) := ((primesLE q).filter qualifies).card
def powerAt (q p : ℕ) : ℕ := if 7 ≤ p ∧ IsWief p then loss (dim q) p else 0

lemma productDiv (q : ℕ) :
    (∏ p ∈ primesLE q, (p:ℤ)^powerAt q p) ∣ (A (dim q)).det := by
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hn
    have H := Nat.coprime_pow_primes (powerAt q a) (powerAt q b)
      (Nat.prime_of_mem_primesLE ha) (Nat.prime_of_mem_primesLE hb) hn
    simpa using Nat.isCoprime_iff_coprime.mpr H
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primesLE hp⟩
  unfold powerAt
  split
  next h => exact determinant _ h.1 h.2
  next => simp

lemma logDiv (q : ℕ) (hn : (A (dim q)).det ≠ 0) :
    ∑ p ∈ primesLE q, (powerAt q p:ℝ)*log p ≤ log ((A (dim q)).det:ℝ) := by
  have hz : (0:ℤ) < ∏ p ∈ primesLE q, (p:ℤ)^powerAt q p := by
    apply prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity
  have hu := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr (productDiv q))
  have hr : (∏ p ∈ primesLE q, (p:ℝ)^powerAt q p) ≤ |((A (dim q)).det:ℝ)| := by exact_mod_cast hu
  have hpos : (0:ℝ) < ∏ p ∈ primesLE q, (p:ℝ)^powerAt q p := by exact_mod_cast hz
  have hh := log_le_log hpos hr
  rw [log_abs,log_prod (fun p hp => by have := (Nat.prime_of_mem_primesLE hp).pos; positivity)] at hh
  simpa only [log_pow] using hh

lemma individual (q p : ℕ) (hq : 70 ≤ q) (hp : p ∈ primesLE q) :
    w q p * log p ≤ 12*((powerAt q p:ℝ)*log p) + 36*log p +
      (if qualifies p then r*q*log q else 0) := by
  have hp0 := Nat.prime_of_mem_primesLE hp
  have hl := hp0.two_le
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by omega)
  have hlp := log_nonneg hp1
  by_cases h : qualifies p
  · rw [ite_eq_left h]
    have hpp : (p:ℝ) ≤ q := by exact_mod_cast Nat.le_of_mem_primesLE hp
    have H := mul_le_mul (wle q p).1 (log_le_log (by linarith) hpp) hlp
      (mul_nonneg rr.1.le (Nat.cast_nonneg q))
    exact H.trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right h,add_zero]
  have hw : w q p ≤ 12*(powerAt q p:ℝ)+36 := by
    apply (wle q p).2.trans
    refine max_le (by positivity) ?_
    by_cases h7 : 7 ≤ p
    · have hpw : IsWief p := by by_contra hn; exact h ⟨by omega,hn⟩
      have : Fact p.Prime := ⟨hp0⟩
      have hs := (finite_bound (dim q) h7 hpw).2
      have hq' : 11*p ≤ q + 12*powerAt q p + 36 ∨ q ≤ p + 12*powerAt q p + 36 := by
        rw [powerAt,ite_eq_left ⟨h7,hpw⟩]
        unfold dim at *; omega
      rcases hq' with hq'|hq'
      · apply (min_le_left _ _).trans
        have : 11*(p:ℝ) ≤ q + 12*(powerAt q p:ℝ) + 36 := by exact_mod_cast hq'
        linarith
      · apply (min_le_right _ _).trans
        have : (q:ℝ) ≤ p + 12*(powerAt q p:ℝ) + 36 := by exact_mod_cast hq'
        linarith
    · apply (min_le_left _ _).trans
      have hh : 11*(p:ℝ) ≤ q := by exact_mod_cast (show 11*p ≤ q by omega)
      exact (sub_nonpos.mpr hh).trans (by positivity)
  linarith [mul_le_mul_of_nonneg_right hw hlp]

theorem combined (q : ℕ) (hq : 70 ≤ q) (hp : q.Prime) (hw : IsWief q) :
    total q ≤ 12*log ((A (dim q)).det:ℝ) + 36*θ q + (N q:ℝ)*(r*q*log q) := by
  have : Fact q.Prime := ⟨hp⟩
  have hn := anchor (m:=dim q) (by omega : 7≤q) (by unfold dim; omega) rfl hw
  have H := sum_le_sum (s:=primesLE q) (fun p h => individual q p hq h)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at H
  rw [theta_eq_sum_primesLE_log]
  exact H.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (logDiv q hn) (by norm_num)) le_rfl) le_rfl)
end Blocks
