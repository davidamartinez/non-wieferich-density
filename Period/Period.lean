module
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.PrimeFin
@[expose] public section

namespace WieferichExcess

private lemma first {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    p ∣ 2 ^ (p - 1) - 1 := by
  have hn : ¬ p ∣ 2 := fun hd => (Nat.not_le_of_lt h) (Nat.le_of_dvd (by decide) hd)
  have he := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hn).symm
  rw [Nat.totient_prime hp] at he
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he.symm

/-- Two applications of LTE to the same exponent separate the forced copies. -/
theorem valuation {p n : ℕ} (hp : p.Prime) (h : 2 < p) (hn : 0 < n)
    (hd : p ∣ 2 ^ n - 1) :
    multiplicity p (2 ^ n - 1) =
      multiplicity p (2 ^ (p - 1) - 1) + multiplicity p n := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hu (k : ℕ) : ¬ p ∣ 2 ^ k := fun he =>
    (Nat.not_le_of_lt h) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow he))
  have hz : ¬ p ∣ p - 1 := fun he => by
    have := Nat.le_of_dvd (by omega : 0 < p - 1) he
    omega
  have hi (k : ℕ) (hk : k ≠ 0) : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) hk
  have h1 := Nat.multiplicity_pow_sub_pow ho (hi n hn.ne') hd (hu n) (by omega : p - 1 ≠ 0)
  have h2 := Nat.multiplicity_pow_sub_pow ho (hi (p-1) (by omega)) (first hp h) (hu _) hn.ne'
  rw [one_pow, ← pow_mul, Nat.mul_comm, pow_mul, multiplicity_eq_zero_of_not_dvd hz, Nat.add_zero] at h1
  rw [one_pow] at h2
  exact h1.symm.trans h2

theorem detects {p n : ℕ} (hp : p.Prime) (h : 2 < p) (hn : 0 < n)
    (hd : p ∣ 2 ^ n - 1) :
    multiplicity p n + 2 ≤ multiplicity p (2 ^ n - 1) ↔
      p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  rw [valuation hp h hn hd, Nat.add_comm _ (multiplicity p n), Nat.add_le_add_iff_left]
  constructor
  · exact pow_dvd_of_le_multiplicity
  · intro hs
    have hf : FiniteMultiplicity p (2 ^ (p - 1) - 1) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.sub_pos_of_lt
        (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : p - 1 ≠ 0))⟩
    exact le_of_not_gt fun hl => hf.not_pow_dvd_of_multiplicity_lt hl hs

theorem third_iff :
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≠ 1093 ∧ p ≠ 3511 ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1) ↔
    (∃ n p : ℕ, 0 < n ∧ p.Prime ∧ 2 < p ∧ p ≠ 1093 ∧ p ≠ 3511 ∧
      p ∣ 2 ^ n - 1 ∧ multiplicity p n + 2 ≤ multiplicity p (2 ^ n - 1)) := by
  constructor
  · rintro ⟨p,hp,h,a,b,w⟩
    exact ⟨p-1,p,by omega,hp,h,a,b,first hp h,(detects hp h (by omega) (first hp h)).mpr w⟩
  · rintro ⟨n,p,hn,hp,h,a,b,hd,hm⟩
    exact ⟨p,hp,h,a,b,(detects hp h hn hd).mp hm⟩

#print axioms valuation
#print axioms detects
#print axioms third_iff
end WieferichExcess

namespace WieferichExcess
open Finset
set_option maxHeartbeats 800000
set_option exponentiation.threshold 5000

lemma dvd_iff (p n : ℕ) : p ∣ 2^n-1 ↔ orderOf (2 : ZMod p) ∣ n := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide)), Nat.ModEq.comm,
    ← ZMod.natCast_eq_natCast_iff, orderOf_dvd_iff_pow_eq_one]
  simp

lemma order1093 : orderOf (2 : ZMod 1093) = 364 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← orderOf_dvd_iff_pow_eq_one, ← dvd_iff]; decide +kernel
  intro p hp hd
  rw [show 364 = 2 * 2 * 7 * 13 by decide] at hd
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)] at hd
  rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ← dvd_iff]
  rcases hd with (((rfl | rfl) | rfl) | rfl) <;> decide +kernel

lemma order3511 : orderOf (2 : ZMod 3511) = 1755 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← orderOf_dvd_iff_pow_eq_one, ← dvd_iff]; decide +kernel
  intro p hp hd
  rw [show 1755 = 3 * 3 * 3 * 5 * 13 by decide] at hd
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)] at hd
  rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ← dvd_iff]
  rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide +kernel

noncomputable def contribution (n p : ℕ) :=
  multiplicity p (2^n-1) - multiplicity p n - 1

noncomputable def count (n : ℕ) :=
  ∑ p ∈ (2^n-1 : ℕ).primeFactors, contribution n p

def baseline (n : ℕ) :=
  (if 364 ∣ n then 1 else 0) + (if 1755 ∣ n then 1 else 0 : ℕ)

def third : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≠ 1093 ∧ p ≠ 3511 ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1

private lemma primeLarge {n p : ℕ} (hn : 0 < n) (hp : p ∈ (2^n-1 : ℕ).primeFactors) :
    2 < p := by
  have hh := Nat.le_of_mem_primeFactors hp
  have he := Nat.even_pow.mpr (show Even (2:ℕ) ∧ n ≠ 0 from ⟨by decide,hn.ne'⟩)
  have he' := even_iff_two_dvd.mp he
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hd := Nat.dvd_of_mem_primeFactors hp
  by_contra! h
  have : p = 2 := by omega
  subst p
  omega

private lemma part1093 {n : ℕ} (hn : 0 < n) (hd : 1093 ∣ 2^n-1) :
    contribution n 1093 = 1 := by
  have hv : multiplicity (1093:ℕ) (2^(1093-1)-1) = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide +kernel) (by decide +kernel)
  rw [contribution, valuation (by norm_num : Nat.Prime 1093) (by decide) hn hd, hv]
  omega

private lemma part3511 {n : ℕ} (hn : 0 < n) (hd : 3511 ∣ 2^n-1) :
    contribution n 3511 = 1 := by
  have hv : multiplicity (3511:ℕ) (2^(3511-1)-1) = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide +kernel) (by decide +kernel)
  rw [contribution, valuation (by norm_num : Nat.Prime 3511) (by decide) hn hd, hv]
  omega

noncomputable def extra (n p : ℕ) : ℕ :=
  if p = 1093 ∨ p = 3511 then 0 else contribution n p

theorem splitCount {n : ℕ} (hn : 0 < n) :
    count n = baseline n + ∑ p ∈ (2^n-1 : ℕ).primeFactors, extra n p := by
  have hm : (2^n-1:ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have ident (p : ℕ) (hp : p ∈ (2^n-1 : ℕ).primeFactors) :
      contribution n p = ((if p = 1093 then 1 else 0) +
        (if p = 3511 then 1 else 0)) + extra n p := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    by_cases h : p = 1093
    · subst p; simp [extra,part1093 hn hd]
    by_cases g : p = 3511
    · subst p; simp [extra,part3511 hn hd]
    simp [extra,h,g]
  have ha : 1093 ∈ (2^n-1:ℕ).primeFactors ↔ 364 ∣ n := by
    rw [Nat.mem_primeFactors_of_ne_zero hm, and_iff_right (by norm_num : Nat.Prime 1093),
      dvd_iff, order1093]
  have hb : 3511 ∈ (2^n-1:ℕ).primeFactors ↔ 1755 ∣ n := by
    rw [Nat.mem_primeFactors_of_ne_zero hm, and_iff_right (by norm_num : Nat.Prime 3511),
      dvd_iff, order3511]
  rw [count, sum_congr rfl ident, sum_add_distrib, sum_add_distrib,
    sum_ite_eq',sum_ite_eq',baseline]
  simp only [ha,hb]

theorem violation {n : ℕ} (hn : 0 < n) :
    baseline n < count n ↔
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≠ 1093 ∧ p ≠ 3511 ∧ p ∣ 2^n-1 ∧
        p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  rw [splitCount hn, Nat.lt_add_right_iff_pos]
  constructor
  · intro hs
    by_contra hex
    have hz (p : ℕ) (hp : p ∈ (2^n-1 : ℕ).primeFactors) : extra n p = 0 := by
      unfold extra
      split
      · rfl
      next h =>
        have hd := Nat.dvd_of_mem_primeFactors hp
        have hP := Nat.prime_of_mem_primeFactors hp
        have hl := primeLarge hn hp
        have hw : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 :=
          fun w => hex ⟨p,hP,hl,fun a => h (.inl a),fun b => h (.inr b),hd,w⟩
        have := mt (detects hP hl hn hd).mp hw
        unfold contribution
        omega
    rw [sum_eq_zero hz] at hs
    omega
  · rintro ⟨p,hp,h,a,b,hd,w⟩
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨p,hp.mem_primeFactors hd
      (Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn.ne')),?_⟩
    have := (detects hp h hn hd).mpr w
    simp only [extra,a,b,or_self,ite_false,contribution]
    omega

end WieferichExcess

namespace WieferichExcess

theorem violates_implies_third {n : ℕ} (hn : 0 < n) (h : baseline n < count n) : third := by
  obtain ⟨p,hp,h2,a,b,_,w⟩ := (violation hn).mp h
  exact ⟨p,hp,h2,a,b,w⟩

theorem third_iff_large :
    third ↔ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ 49140 ∣ n ∧ 2 < count n := by
  constructor
  · rintro ⟨p,hp,h2,a,b,w⟩ B
    let n := 49140 * (p-1) * (B+1)
    have hpos : 0 < 49140 * (p-1) := by omega
    have hgt : B < n :=
      Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hpos)
    have hd : 49140 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hd' : p-1 ∣ n := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have he : p ∣ 2^n-1 := (dvd_iff p n).mpr (((dvd_iff p (p-1)).mp (first hp h2)).trans hd')
    have hi := (violation (show 0 < n by omega)).mpr ⟨p,hp,h2,a,b,he,w⟩
    have ha := dvd_trans (show 364 ∣ 49140 by decide) hd
    have hb := dvd_trans (show 1755 ∣ 49140 by decide) hd
    simp [baseline,ha,hb] at hi
    exact ⟨n,hgt,hd,hi⟩
  · intro h
    obtain ⟨n,hn,_,hc⟩ := h 0
    apply violates_implies_third hn
    unfold baseline
    split <;> split <;> omega

theorem two_only_iff :
    ¬third ↔ ∀ n : ℕ, 0 < n → count n = baseline n := by
  constructor
  · intro no n hn
    have h : ¬baseline n < count n := fun hi => no (violates_implies_third hn hi)
    have hsplit := splitCount hn
    omega
  · intro h ht
    obtain ⟨n,hn,_,hc⟩ := third_iff_large.mp ht 0
    rw [h n hn] at hc
    unfold baseline at hc
    split at hc <;> split at hc <;> omega

theorem baseline_period (n : ℕ) : baseline (n+49140) = baseline n := by
  unfold baseline
  have ha : 364 ∣ n + 49140 ↔ 364 ∣ n := by omega
  have hb : 1755 ∣ n + 49140 ↔ 1755 ∣ n := by omega
  simp only [ha,hb]

#print axioms splitCount
#print axioms violation
#print axioms third_iff_large
#print axioms two_only_iff
#print axioms baseline_period
end WieferichExcess

namespace WieferichExcess

/-- A third prime forces violations on a whole arithmetic progression. -/
theorem progression (ht : third) :
    ∃ d : ℕ, 0 < d ∧ 49140 ∣ d ∧ ∀ n : ℕ, 0 < n → d ∣ n → 2 < count n := by
  obtain ⟨d,hpos,hm,hc⟩ := third_iff_large.mp ht 0
  have hb (m : ℕ) (h : 49140 ∣ m) : baseline m = 2 := by
    have ha := dvd_trans (show 364 ∣ 49140 by decide) h
    have hb := dvd_trans (show 1755 ∣ 49140 by decide) h
    simp [baseline,ha,hb]
  rw [← hb d hm] at hc
  obtain ⟨p,hp,h,a,b,hd,w⟩ := (violation hpos).mp hc
  refine ⟨d,hpos,hm,?_⟩
  intro n hn hdn
  rw [← hb n (hm.trans hdn)]
  exact (violation hn).mpr ⟨p,hp,h,a,b,(dvd_iff p n).mpr (((dvd_iff p d).mp hd).trans hdn),w⟩

#print axioms progression
end WieferichExcess
