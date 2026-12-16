module
public import Radical
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
@[expose] public section
namespace WieferichExcess
open Finset
set_option maxHeartbeats 1500000

noncomputable def rest (n : ℕ) :=
  ∏ p ∈ (2^n-1 : ℕ).primeFactors, p ^ extra n p

def known (n : ℕ) : ℕ :=
  (if 364 ∣ n then 1093 else 1) * (if 1755 ∣ n then 3511 else 1)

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

lemma splitG {n : ℕ} (hn : 0 < n) : gain n = known n * rest n := by
  have hm : (2^n-1:ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have ident (p : ℕ) (hp : p ∈ (2^n-1 : ℕ).primeFactors) :
      p ^ contribution n p = ((if p = 1093 then 1093 else 1) *
        (if p = 3511 then 3511 else 1)) * p ^ extra n p := by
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
  rw [gain, prod_congr rfl ident, prod_mul_distrib, prod_mul_distrib,
    prod_ite_eq',prod_ite_eq',known,rest]
  simp only [ha,hb]

lemma no_extra (h : ¬third) {n : ℕ} (hn : 0 < n) : gain n = known n := by
  have hz := splitCount hn
  rw [two_only_iff.mp h n hn] at hz
  have hh : ∑ p ∈ (2^n-1:ℕ).primeFactors, extra n p = 0 := by omega
  have h0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hh
  have hr : rest n = 1 := prod_eq_one (fun p hp => by rw [h0 p hp,pow_zero])
  rw [splitG hn,hr,mul_one]

lemma known_full {n : ℕ} (h : 49140 ∣ n) : known n = 3837523 := by
  have ha := dvd_trans (show 364 ∣ 49140 by decide) h
  have hb := dvd_trans (show 1755 ∣ 49140 by decide) h
  simp [known,ha,hb]

lemma lowerG {n p : ℕ} (hn : 0 < n) (ht : 49140 ∣ n) (hp : p.Prime)
    (hl : 2 < p) (a : p ≠ 1093) (b : p ≠ 3511)
    (hd : p ∣ 2^n-1) (hw : p^2 ∣ 2^(p-1)-1) :
    3837523 * p ≤ gain n := by
  have hm : (2^n-1:ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have hmemb := hp.mem_primeFactors hd hm
  have he : 0 < extra n p := by
    have := (detects hp hl hn hd).mpr hw
    simp only [extra,a,b,or_self,ite_false,contribution]
    omega
  have hr : 0 < rest n := prod_pos fun i hi => pow_pos (Nat.pos_of_mem_primeFactors hi) _
  rw [splitG hn,known_full ht]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd hr
  exact (dvd_pow_self _ he.ne').trans (dvd_prod_of_mem (fun i => i ^ extra n i) hmemb)

lemma four_bound {n : ℕ} (hn : 0 < n) (h : 4 ∣ n) :
    4 * Nat.gcd n (2^n-1) ≤ n := by
  have he := even_iff_two_dvd.mp (Nat.even_pow.mpr (show Even (2:ℕ) ∧ n ≠ 0 from ⟨by decide,hn.ne'⟩))
  have hi : 0 < (2:ℕ)^n := pow_pos (by decide) _
  have ho : Odd (2^n-1:ℕ) := Nat.odd_iff.mpr (by omega)
  have hc : Nat.Coprime 4 (Nat.gcd n (2^n-1)) :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) ((Nat.coprime_two_left.mpr ho).pow_left 2)
  exact Nat.le_of_dvd hn (hc.mul_dvd_of_dvd_of_dvd h (Nat.gcd_dvd_left _ _))

theorem ceilingG (h : ¬third) {n : ℕ} (hn : 0 < n) :
    4 * (Nat.gcd n (2^n-1) * gain n) ≤ 3837523 * n := by
  have hh := Nat.le_of_dvd hn (Nat.gcd_dvd_left n (2^n-1))
  rw [no_extra h hn,known]
  by_cases ha : 364 ∣ n
  · have := four_bound hn (dvd_trans (by decide : 4 ∣ 364) ha)
    simp only [ha,ite_true]
    split <;> omega
  · simp only [ha,ite_false]
    split <;> omega

theorem beyond48 {p : ℕ} (hp : p.Prime) (hl : 2 < p) (hw : p^2 ∣ 2^(p-1)-1) :
    48 < p := by
  by_contra! h
  interval_cases p <;> revert hw hp <;> decide +kernel

end WieferichExcess
namespace WieferichExcess

lemma peak (j : ℕ) : 4 * Nat.gcd (49140 * 3^j) (2^(49140 * 3^j)-1) = 49140 * 3^j := by
  let n := 49140 * 3^j
  have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have he : n = 4 * (455 * 3^(j+3)) := by unfold n; rw [pow_add]; ring
  have hdiv : 49140 ∣ n := Nat.dvd_mul_right _ _
  have h3 : 3 ∣ 2^n-1 := (dvd_iff _ _).mpr
    (((dvd_iff 3 2).mp (by decide)).trans ((by decide : 2 ∣ 49140).trans hdiv))
  have h455 : 455 ∣ 2^n-1 := (dvd_iff _ _).mpr
    (((dvd_iff 455 12).mp (by decide)).trans ((by decide : 12 ∣ 49140).trans hdiv))
  have hx : 3^(j+3) ∣ n := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hy := (Nat.pow_dvd_iff_le_multiplicity (by decide : 3 ≠ 1) hn.ne').mp hx
  have hv := valuation Nat.prime_three (by decide) hn h3
  have hz : 3^(j+3) ∣ 2^n-1 := pow_dvd_of_le_multiplicity (by omega)
  have hc := (by decide : Nat.Coprime 455 3).pow_right (j+3)
  have ha := Nat.dvd_gcd (show 455 * 3^(j+3) ∣ n by rw [he]; exact dvd_mul_left _ _)
    (hc.mul_dvd_of_dvd_of_dvd h455 hz)
  have hb := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) ha
  have hu := four_bound hn ((by decide : 4 ∣ 49140).trans hdiv)
  change 4 * Nat.gcd n (2^n-1) = n
  omega

#print axioms peak
#print axioms ceilingG
#print axioms lowerG
end WieferichExcess
