module
public import Period
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section

namespace WieferichExcess
open Finset

/-- Product of the distinct prime divisors. Only positive arguments are used below. -/
noncomputable def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p

/-- Product retaining the excess exponents after removing one copy and the gcd. -/
noncomputable def gain (n : ℕ) :=
  ∏ p ∈ (2^n-1 : ℕ).primeFactors, p ^ contribution n p

theorem rad_pos {m : ℕ} : 0 < rad m :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

private lemma gcdProduct {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) :
    Nat.gcd n m = ∏ p ∈ m.primeFactors, p ^ (Nat.gcd n m).factorization p := by
  have hg := (Nat.gcd_pos_of_pos_left m hn).ne'
  refine (Nat.prod_primeFactors_pow_factorization hg).trans ?_
  apply prod_subset (Nat.primeFactors_mono (Nat.gcd_dvd_right n m) hm)
  intro p hp hx
  have hnd : ¬ p ∣ Nat.gcd n m :=
    fun h => hx ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors h hg)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

private lemma exponent_split {n p : ℕ} (hn : 0 < n)
    (hp : p ∈ (2^n-1 : ℕ).primeFactors) :
    (2^n-1 : ℕ).factorization p =
      1 + (Nat.gcd n (2^n-1)).factorization p + contribution n p := by
  have hm : (2^n-1 : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have hP := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have h : 2 < p := by
    have he := even_iff_two_dvd.mp (Nat.even_pow.mpr
      (show Even (2:ℕ) ∧ n ≠ 0 from ⟨by decide,hn.ne'⟩))
    have h2 := hP.two_le
    by_contra! h
    have : p = 2 := by omega
    subst p
    omega
  have hnd : ¬ p ∣ 2 := fun hd => (Nat.not_le_of_lt h) (Nat.le_of_dvd (by decide) hd)
  have he := Nat.ModEq.pow_totient (hP.coprime_iff_not_dvd.mpr hnd).symm
  rw [Nat.totient_prime hP] at he
  have hfirst : p ∣ 2 ^ (p - 1) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he.symm
  have hfin : FiniteMultiplicity p (2 ^ (p - 1) - 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.sub_pos_of_lt
      (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : p - 1 ≠ 0))⟩
  have hv := valuation hP h hn hd
  have hpos := multiplicity_pos_of_dvd hfirst hfin
  rw [Nat.factorization_gcd hn.ne' hm, Finsupp.inf_apply, Nat.factorization_def _ hP,
    Nat.factorization_def _ hP, contribution]
  change _ = 1 + min _ _ + _
  omega

theorem radical_eq {n : ℕ} (hn : 0 < n) :
    (2^n-1) = rad (2^n-1) * Nat.gcd n (2^n-1) * gain n := by
  have hm : (2^n-1 : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn.ne')
  refine (Nat.prod_primeFactors_pow_factorization hm).trans ?_
  rw [rad, gain, gcdProduct hn hm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [exponent_split hn hp, pow_add, pow_add, pow_one]

#print axioms rad_pos
#print axioms radical_eq
end WieferichExcess
