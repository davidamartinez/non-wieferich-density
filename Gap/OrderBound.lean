module
public import Period
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public section

namespace WieferichExcess

private lemma power_gap {k : ℕ} (hk : 4 ≤ k) : 2 * (k+2) < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ]
    omega

/-- The factor 6 comes from excluding the two smallest possible odd primes
of the form 1 + a multiple of twice the prescribed 2-power. -/
theorem order_bound {p q : ℕ} (hp : 48 < p) (hq : q.Prime) (ho : 2 < q)
    (hle : q ≤ p) {k : ℕ} (hk : 2^k ∣ orderOf (2 : ZMod q)) : 6 * 2^k < p := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases hsmall : k ≤ 3
  · have H : 2^k ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) hsmall
    omega
  have hn : (2 : ZMod q) ≠ 0 := by
    have hh : ¬ q ∣ 2 := fun hd => (not_le_of_gt ho) (Nat.le_of_dvd (by decide) hd)
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp hh
  have hd : 8 ∣ q-1 := by
    have hu : (2:ℕ)^3 ∣ 2^k := pow_dvd_pow _ (by omega)
    exact hu.trans (hk.trans (ZMod.orderOf_dvd_card_sub_one hn))
  obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).mpr
    (Or.inl (by omega))
  have hz : a ≠ 0 := by
    intro he
    rw [he,zero_mul] at ha
    exact hn ha
  have hhalf : (2 : ZMod q) ^ ((q-1)/2) = 1 := by
    rw [ha,← sq,← pow_mul,show 2*((q-1)/2)=q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hz
  obtain ⟨t,ht⟩ := hk.trans (orderOf_dvd_of_pow_eq_one hhalf)
  by_contra! h
  have hpos : 0 < 2^k := Nat.pow_pos (by decide)
  have hc : t=1 ∨ t=2 := by
    by_cases h3 : 3 ≤ t
    · have hmul := Nat.mul_le_mul_left (2^k) h3
      omega
    by_cases h0 : t=0
    · rw [h0,mul_zero] at ht
      omega
    omega
  have H : ∃ j : ℕ, j ≤ k+2 ∧ q = 2^j + 1 := by
    rcases hc with rfl | rfl
    · refine ⟨k+1,by omega,?_⟩
      rw [pow_succ]
      omega
    · refine ⟨k+2,le_rfl,?_⟩
      rw [pow_succ,pow_succ]
      omega
  obtain ⟨j,hj,hqj⟩ := H
  have hm : (2 : ZMod q) ^ j = -1 := by
    have hu := congrArg (fun n : ℕ => (n : ZMod q)) hqj.symm
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] at hu
    exact eq_neg_of_add_eq_zero_left hu
  have he : (2 : ZMod q) ^ (j*2) = 1 := by rw [pow_mul,hm,neg_one_sq]
  have hb : 2^k ≤ j*2 := by
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0,pow_zero] at hqj
      omega
    exact Nat.le_of_dvd (by omega) (hk.trans (orderOf_dvd_of_pow_eq_one he))
  have hh := power_gap (k:=k) (by omega)
  omega

end WieferichExcess
