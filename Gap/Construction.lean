module
public import Period
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.NormNum.Prime
public section

namespace WieferichExcess

private lemma splitLcm {q k a b : ℕ} (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : q^k ∣ Nat.lcm a b) : q^k ∣ a ∨ q^k ∣ b := by
  rw [hq.pow_dvd_iff_le_factorization (Nat.lcm_pos ha hb).ne',
    Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply, le_max_iff] at h
  rwa [hq.pow_dvd_iff_le_factorization ha.ne',hq.pow_dvd_iff_le_factorization hb.ne']

private def Admissible (p n : ℕ) : Prop :=
  0 < n ∧ (∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) ∧ (∀ k : ℕ, 2^k ∣ n → 6 * 2^k < p)

private lemma combineLCM {p m n : ℕ} (hm : Admissible p m) (hn : Admissible p n) :
    Admissible p (Nat.lcm m n) := by
  refine ⟨Nat.lcm_pos hm.1 hn.1, ?_, ?_⟩
  · intro q hq hd
    have H := splitLcm (k:=1) hq hm.1 hn.1 (by simpa using hd)
    simp only [pow_one] at H
    exact H.elim (hm.2.1 q hq) (hn.2.1 q hq)
  · intro k hd
    exact (splitLcm Nat.prime_two hm.1 hn.1 hd).elim (hm.2.2 k) (hn.2.2 k)

private lemma baseA {p : ℕ} (hl : 48 < p) : Admissible p 49140 := by
  refine ⟨by decide,?_,?_⟩
  · intro q hq hd
    rw [show 49140 = 2*2*3*3*3*5*7*13 by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)] at hd
    omega
  · intro k hk
    have h : k ≤ 2 := by
      by_contra! h
      exact (by decide : ¬(2:ℕ)^3 ∣ 49140) ((pow_dvd_pow 2 h).trans hk)
    have hle : (2:ℕ)^k ≤ 2^2 := Nat.pow_le_pow_right (by decide) h
    omega

private lemma threeA {p : ℕ} (hl : 48 < p) (B : ℕ) : Admissible p (3^B) := by
  refine ⟨pow_pos (by decide) _,?_,?_⟩
  · intro q hq hd
    have := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow hd)
    omega
  · intro k hk
    by_cases h : k = 0
    · subst k; simp; omega
    · have h2 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (dvd_pow_self 2 h) hk)
      omega

private lemma extendOrders {p : ℕ} (hl : 48 < p)
    (hbound : ∀ {q : ℕ}, q.Prime → 2 < q → q ≤ p → ∀ {k : ℕ},
      2^k ∣ orderOf (2 : ZMod q) → 6 * 2^k < p)
    (B t : ℕ) (ht : t ≤ p) :
    ∃ n : ℕ, B < n ∧ 49140 ∣ n ∧ Admissible p n ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ≤ t → orderOf (2 : ZMod q) ∣ n := by
  induction t with
  | zero =>
    have h := combineLCM (baseA hl) (threeA hl B)
    refine ⟨_, ?_, Nat.dvd_lcm_left _ _, h, ?_⟩
    · have hB : B < 3^B := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
      exact lt_of_lt_of_le hB (Nat.le_of_dvd h.1 (Nat.dvd_lcm_right _ _))
    · intros; omega
  | succ t ih =>
    obtain ⟨n,hB,hd,hn,hq⟩ := ih (by omega)
    by_cases h : (t+1).Prime ∧ 2 < t+1
    · let u := orderOf (2 : ZMod (t+1))
      have hu : u ∣ (t+1)-1 := by
        have hno : ¬ (t+1) ∣ 2 := fun hd => (Nat.not_le_of_lt h.2) (Nat.le_of_dvd (by decide) hd)
        have he := Nat.ModEq.pow_totient (h.1.coprime_iff_not_dvd.mpr hno).symm
        rw [Nat.totient_prime h.1] at he
        exact (dvd_iff _ _).mp ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he.symm)
      have ha : Admissible p u := by
        refine ⟨Nat.pos_of_dvd_of_pos hu (by omega), ?_, fun _ hk => hbound h.1 h.2 ht hk⟩
        intro r _ hr
        have := Nat.le_of_dvd (show 0 < (t+1)-1 by omega) (hr.trans hu)
        omega
      have hh := combineLCM hn ha
      have hm := Nat.dvd_lcm_left n u
      refine ⟨_, lt_of_lt_of_le hB (Nat.le_of_dvd hh.1 hm),hd.trans hm,hh,?_⟩
      intro q hp h2 ht'
      by_cases he : q = t+1
      · subst q; exact Nat.dvd_lcm_right n u
      exact (hq q hp h2 (by omega)).trans hm
    · refine ⟨n,hB,hd,hn,?_⟩
      intro q hp h2 ht'
      have hne : q ≠ t+1 := by rintro rfl; exact h ⟨hp,h2⟩
      exact hq q hp h2 (by omega)

theorem construct {p : ℕ} (hp : p.Prime) (hl : 48 < p)
    (hbound : ∀ {q : ℕ}, q.Prime → 2 < q → q ≤ p → ∀ {k : ℕ},
      2^k ∣ orderOf (2 : ZMod q) → 6 * 2^k < p)
    (B : ℕ) : ∃ n : ℕ, B < n ∧ 49140 ∣ n ∧ p ∣ 2^n-1 ∧ 6*n < p * Nat.gcd n (2^n-1) := by
  obtain ⟨n,hB,hd,hn,hq⟩ := extendOrders hl hbound B p le_rfl
  refine ⟨n,hB,hd,(dvd_iff _ _).mpr (hq p hp (by omega) le_rfl),?_⟩
  let k := multiplicity (2:ℕ) n
  let g := Nat.gcd n (2^n-1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn.1
  have hk : 6 * 2^k < p := hn.2.2 _ (pow_dvd_of_le_multiplicity le_rfl)
  have hdiv : n ∣ 2^k * g := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q j hpr hj
    by_cases hzero : j = 0
    · simp [hzero]
    by_cases htwo : q = 2
    · subst q
      have hle : j ≤ k := (Nat.pow_dvd_iff_le_multiplicity (by decide) hn.1.ne').mp hj
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _
    have h2 : 2 < q := by have := hpr.two_le; omega
    have hu := hn.2.1 q hpr ((dvd_pow_self q hzero).trans hj)
    have hq' := (dvd_iff q n).mpr (hq q hpr h2 hu)
    have hv := valuation hpr h2 hn.1 hq'
    have hle := (Nat.pow_dvd_iff_le_multiplicity hpr.ne_one hn.1.ne').mp hj
    have hx : q^j ∣ 2^n-1 := pow_dvd_of_le_multiplicity (by omega)
    exact dvd_mul_of_dvd_right (Nat.dvd_gcd hj hx) _
  have hn' := Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) k) hg) hdiv
  have hu := Nat.mul_le_mul_left 6 hn'
  rw [← Nat.mul_assoc] at hu
  exact lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_right hk hg)

#print axioms construct
end WieferichExcess
