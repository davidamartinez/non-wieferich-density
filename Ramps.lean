module
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import SquareAudit
@[expose] public section
open Finset Real Filter Topology Chebyshev Asymptotics
namespace Blocks
-- Adapted from H. Bachmann, NonWolstenholme/Asymp.lean through primeRamp_lin,
-- imports, namespace and module system changed. Apache-2.0, see LICENSE.


/-- `∑_{p ≤ X} (X - p) log p`. -/
noncomputable def primeRamp (X : ℝ) : ℝ := ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p

theorem primeRamp_nat (n : ℕ) : primeRamp n = ∑ j ∈ range n, θ (j : ℝ) := by
  induction n with
  | zero => simp [primeRamp, Finset.filter_singleton, Nat.not_prime_zero]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [primeRamp, Nat.floor_natCast, sum_filter]
    rw [sum_Icc_succ_top (by omega)]
    rw [theta_eq_sum_Icc, Nat.floor_natCast, sum_filter, ← sum_add_distrib]
    push_cast
    simp only [sub_self, zero_mul, ite_self, add_zero]
    apply sum_congr rfl; intro p _
    split_ifs <;> ring

theorem primeRamp_eq (X : ℝ) : primeRamp X = primeRamp ⌊X⌋₊ + (X - ⌊X⌋₊) * θ X := by
  simp only [primeRamp, Nat.floor_natCast, theta_eq_sum_Icc, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro p _; ring

theorem primeRamp_nat_tendsto : Tendsto (fun n : ℕ => primeRamp n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h1 : (fun j : ℕ => θ (j : ℝ) - j) =o[atTop] (fun j : ℕ => (j : ℝ)) :=
    isEquivalent_theta_id.isLittleO.comp_tendsto tendsto_natCast_atTop_atTop
  have hsum : ∀ n : ℕ, ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    intro n
    have := sum_range_id_mul_two n
    have h2 : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = (n * (n - 1) : ℕ) := by exact_mod_cast this
    push_cast at h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_sub hn] at h2; push_cast at h2; linarith
  have hg : Tendsto (fun n : ℕ => ∑ i ∈ range n, (i : ℝ)) atTop atTop := by
    simp only [hsum]
    apply tendsto_atTop_mono (f := fun n : ℕ => ((n : ℝ) - 1) / 2)
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    · apply Tendsto.atTop_div_const (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (h1.sum_range (fun j => Nat.cast_nonneg j) hg).tendsto_div_nhds_zero
  have h3 : Tendsto (fun n : ℕ => (∑ i ∈ range n, (i : ℝ)) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    simp only [hsum]
    have : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
      ((tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div_const 2)
    rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 := (h2.mul h3).add h3
  rw [zero_mul, zero_add] at h4
  apply h4.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < ∑ i ∈ range n, (i : ℝ) := by
    rw [hsum]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos _ (by norm_num); nlinarith
  rw [primeRamp_nat, sum_sub_distrib]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem primeRamp_tendsto : Tendsto (fun X : ℝ => primeRamp X / X ^ 2) atTop (𝓝 (1 / 2)) := by
  have hA := (primeRamp_nat_tendsto.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    ((tendsto_nat_floor_div_atTop (R := ℝ)).pow 2)
  rw [one_pow, mul_one] at hA
  -- error term (X - ⌊X⌋) θ X / X² → 0
  have hB : Tendsto (fun X : ℝ => (X - ⌊X⌋₊) * θ X / X ^ 2) atTop (𝓝 0) := by
    have hC : Tendsto (fun X : ℝ => Real.log 4 / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero' _ _ hC
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have := Nat.floor_le (show 0 ≤ X by linarith)
      have := theta_nonneg X
      apply div_nonneg (mul_nonneg (by linarith) this) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have h1 := Nat.floor_le (show 0 ≤ X by linarith)
      have h2 := Nat.lt_floor_add_one X
      have h3 := theta_nonneg X
      have h4 := theta_le_log4_mul_x (show 0 ≤ X by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (X - ⌊X⌋₊) * θ X ≤ θ X := by nlinarith
      nlinarith
  have := hA.add hB
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hfl : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hX)
  rw [primeRamp_eq X]
  simp only [Function.comp]
  have : X ≠ 0 := by positivity
  have : (⌊X⌋₊ : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_div (a b : ℝ) : Tendsto (fun m : ℕ => (a * m + b) / m) atTop (𝓝 a) := by
  have : Tendsto (fun m : ℕ => a + b / m) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat b)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_atTop (a b : ℝ) (ha : 0 < a) : Tendsto (fun m : ℕ => a * m + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem asymp_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => θ (a * m + b) / m) atTop (𝓝 a) := by
  have := (tendsto_theta_div_atTop.comp (asymp_lin_atTop a b ha)).mul (asymp_lin_div a b)
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

theorem asymp_psi_sub_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (ψ (a * m + b) - θ (a * m + b)) / m) atTop (𝓝 0) := by
  have := (isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp (asymp_lin_atTop a b ha)).mul
    (asymp_lin_div a b)
  rw [zero_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, Pi.sub_apply, id]
  field_simp

theorem primeRamp_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => primeRamp (a * m + b) / (m : ℝ) ^ 2) atTop (𝓝 (a ^ 2 / 2)) := by
  have := (primeRamp_tendsto.comp (asymp_lin_atTop a b ha)).mul ((asymp_lin_div a b).pow 2)
  rw [show 1 / 2 * a ^ 2 = a ^ 2 / 2 by ring] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp


end Blocks
