module
public import Density
public import Mathlib.Data.Nat.ModEq
public section
open Filter Finset
open scoped Classical

-- Independent restatement using modular congruence, with no custom definitions.
theorem base_two_nonWieferich_density :
    (10 : ℝ) / 11 - Real.sqrt ((13 : ℝ) / 22) ≤
      Filter.liminf (fun x : ℕ =>
        (((Finset.Icc 0 x).filter (fun p : ℕ =>
          Nat.Prime p ∧ 2 < p ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card : ℝ) /
          (Nat.primeCounting x : ℝ)) Filter.atTop := by
  have H (x : ℕ) : ((Finset.Icc 0 x).filter (fun p : ℕ =>
          Nat.Prime p ∧ 2 < p ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card = Blocks.N x := by
    unfold Blocks.N
    congr 1
    ext p
    have H1 : 1 ≤ 2^(p-1) := Nat.one_le_pow _ _ (by decide)
    have H2 : (2^(p-1) ≡ 1 [MOD p^2]) ↔ p^2 ∣ 2^(p-1)-1 := by
      rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' H1]
    simp [Nat.primesLE_eq_filter_Icc_zero,Blocks.qualifies,Blocks.IsWief,H2,and_assoc]
  simp_rw [H]
  exact Blocks.density

#print base_two_nonWieferich_density
#print axioms base_two_nonWieferich_density
