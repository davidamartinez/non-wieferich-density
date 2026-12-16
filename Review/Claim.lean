module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.LiminfLimsup
@[expose] public section

/- A reader can inspect and elaborate this statement with Mathlib alone.
   Only definitions appear here. -/
namespace Reader
open scoped Classical

noncomputable def proportion (x : ℕ) : ℝ :=
  (((Finset.Icc 0 x).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 < p ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card : ℝ) /
    (Nat.primeCounting x : ℝ)

def explicitBound : Prop :=
  ((10 : ℝ) / 11 - Real.sqrt (13 / 22)) / (1 - (2 + Real.sqrt (143 / 288)) / 22)
    ≤ Filter.liminf proportion Filter.atTop

def strictBound : Prop := (4 : ℝ) / 25 < Filter.liminf proportion Filter.atTop

end Reader
