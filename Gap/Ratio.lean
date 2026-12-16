module
public import Bounds
public import Construction
public import OrderBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
@[expose] public section

namespace WieferichExcess

/-- De Koninck and Doyon's normalized radical ratio, used only for n > 0. -/
noncomputable def ratio (n : ℕ) : ℚ :=
  ((2^n-1 : ℕ) : ℚ) / ((n : ℚ) * (rad (2^n-1) : ℚ))

lemma ratio_eq {n : ℕ} (hn : 0 < n) :
    ratio n = ((Nat.gcd n (2^n-1) * gain n : ℕ) : ℚ) / n := by
  have hr : (0 : ℚ) < rad (2^n-1) := by exact_mod_cast (rad_pos (m:=2^n-1))
  have h : (0 : ℚ) < n := by exact_mod_cast hn
  unfold ratio
  apply (div_eq_div_iff (mul_pos h hr).ne' h.ne').mpr
  conv_lhs => lhs; arg 1; rw [radical_eq hn]
  push_cast
  ring

theorem ceiling (h : ¬third) {n : ℕ} (hn : 0 < n) :
    ratio n ≤ 3837523 / 4 := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  rw [ratio_eq hn, div_le_div_iff₀ hp (by decide), mul_comm _ (4 : ℚ)]
  exact_mod_cast ceilingG h hn

theorem attains (h : ¬third) (j : ℕ) :
    ratio (49140 * 3^j) = 3837523 / 4 := by
  let n := 49140 * 3^j
  have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  change ratio n = _
  rw [ratio_eq hn, div_eq_div_iff hp.ne' (by decide),no_extra h hn,known_full (Nat.dvd_mul_right 49140 _)]
  have he : 4 * Nat.gcd n (2^n-1) = n := peak j
  have hx : Nat.gcd n (2^n-1) * 3837523 * 4 = 3837523 * n := by omega
  exact_mod_cast hx

theorem large_values (h : third) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 49140 ∣ n ∧ 24 * (3837523 / 4) < ratio n := by
  obtain ⟨p,hp,hl,a,b,hw⟩ := h
  have h48 := beyond48 hp hl hw
  obtain ⟨n,hB,ht,hd,hg⟩ := construct hp h48
    (fun {_} hq ho hle {_} hk => order_bound h48 hq ho hle hk) B
  have hn : 0 < n := by omega
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨n,hB,ht,?_⟩
  have hb := Nat.mul_le_mul_left (Nat.gcd n (2^n-1)) (lowerG hn ht hp hl a b hd hw)
  have hx : 23025138 * n < Nat.gcd n (2^n-1) * gain n := by
    refine lt_of_lt_of_le ?_ hb
    calc
      _ = 3837523 * (6*n) := by ring
      _ < 3837523 * (p * Nat.gcd n (2^n-1)) := Nat.mul_lt_mul_of_pos_left hg (by decide)
      _ = _ := by ring
  rw [ratio_eq hn, show (24 : ℚ) * (3837523 / 4) = 23025138 by norm_num, lt_div_iff₀ hq]
  exact_mod_cast hx

/-- A single strict breach forces arbitrarily late values above 24 times the ceiling. -/
theorem factor24 :
    (∃ n : ℕ, 0 < n ∧ (3837523 / 4 : ℚ) < ratio n) ↔
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ 49140 ∣ n ∧ 24 * (3837523 / 4) < ratio n := by
  constructor
  · rintro ⟨n,hn,hv⟩
    exact large_values (by by_contra h; exact (not_lt_of_ge (ceiling h hn)) hv)
  · intro h
    obtain ⟨n,hn,_,hv⟩ := h 0
    exact ⟨n,hn,lt_trans (by norm_num) hv⟩

theorem third_iff_breach :
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≠ 1093 ∧ p ≠ 3511 ∧ p^2 ∣ 2^(p-1)-1) ↔
      ∃ n : ℕ, 0 < n ∧ (3837523 / 4 : ℚ) < ratio n := by
  constructor
  · exact fun h => factor24.mpr (large_values h)
  · rintro ⟨n,hn,hv⟩
    by_contra h
    exact (not_lt_of_ge (ceiling h hn)) hv

#print axioms ceiling
#print axioms attains
#print axioms large_values
#print axioms factor24
#print axioms third_iff_breach
end WieferichExcess

namespace WieferichExcess

/-- Under the two-prime hypothesis the ceiling is attained arbitrarily late. -/
theorem late_peaks (h : ¬third) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ ratio n = 3837523 / 4 := by
  refine ⟨49140 * 3^B, ?_, attains h B⟩
  exact lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3))
    (Nat.le_mul_of_pos_left _ (by decide))

#print axioms late_peaks
end WieferichExcess
