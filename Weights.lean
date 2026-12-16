module
public import Ramps
public import FiniteBound
@[expose] public section
noncomputable section
namespace Blocks
open Finset Real Filter Topology Chebyshev SquareAudit
open Nat (primesLE)
def r : ℝ := h/2
lemma rr : 0 < r ∧ r < 5/6 := by unfold r; constructor <;> linarith [hr.1,hr.2]
lemma rsq : r^2 = 143/288 := by unfold r; nlinarith [hs]

def ramp (a : ℝ) (q p : ℕ) := max (a*q - p) 0
def w (q p : ℕ) := 11*(ramp (1/11) q p - ramp ((1+r)/11) q p)
    + ramp 1 q p - ramp (1-r) q p
def total (q : ℕ) := ∑ p ∈ primesLE q, w q p * log p

lemma ramp_sum {a : ℝ} (ha : 0<a) (hb : a≤1) (q : ℕ) :
    ∑ p ∈ primesLE q, ramp a q p * log p = primeRamp (a*q) := by
  rw [primeRamp, Nat.primesLE_eq_filter_Icc_zero]
  let s := (Icc 0 ⌊a*q⌋₊).filter Nat.Prime
  let t := (Icc 0 q).filter Nat.Prime
  have sub : s ⊆ t := by
    have hh : ⌊a*q⌋₊ ≤ q := Nat.floor_le_of_le (by nlinarith)
    intro p hp
    simp [s,t] at *; exact ⟨le_trans hp.1 hh,hp.2⟩
  rw [← sum_subset sub (f:=fun p => ramp a q p * log p) (by
    intro p hp hnp
    have hh : ⌊a*q⌋₊ < p := by simp [s,t] at hp hnp; by_contra! h; exact hnp h hp.2
    have hx : a*q < p := Nat.lt_of_floor_lt hh
    simp [ramp,max_eq_right (sub_nonpos.mpr hx.le)])]
  apply sum_congr rfl
  intro p hp
  have hh : p ≤ ⌊a*q⌋₊ := (mem_Icc.mp (mem_filter.mp hp).1).2
  have hx : (p:ℝ) ≤ a*q := (Nat.le_floor_iff (by positivity)).mp hh
  rw [ramp,max_eq_left (sub_nonneg.mpr hx)]

lemma rampLim {a : ℝ} (ha : 0<a) (hb : a≤1) :
    Tendsto (fun q : ℕ => (∑ p ∈ primesLE q, ramp a q p * log p) / (q:ℝ)^2) atTop (𝓝 (a^2/2)) := by
  simpa only [ramp_sum ha hb,add_zero] using primeRamp_lin a 0 ha

lemma totalLim : Tendsto (fun q : ℕ => total q / (q:ℝ)^2) atTop (𝓝 (r*c+13/48)) := by
  have ht := ((((rampLim (a:=1/11) (by norm_num) (by norm_num)).sub
    (rampLim (a:=(1+r)/11) (by linarith [rr.1]) (by linarith [rr.2]))).const_mul 11).add
    (rampLim (a:=1) one_pos le_rfl)).sub (rampLim (a:=1-r) (by linarith [rr.2]) (by linarith [rr.1]))
  have he : 11*((1/11:ℝ)^2/2-((1+r)/11)^2/2)+1^2/2-(1-r)^2/2 = r*c+13/48 := by
    unfold c r; nlinarith [hs]
  rw [he] at ht
  apply ht.congr
  intro q
  simp only [total,w,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

lemma wle (q p : ℕ) :
    w q p ≤ r*q ∧ w q p ≤ max 0 (min (11*(p:ℝ)-q) (q-p)) := by
  have h0 := mul_nonneg rr.1.le (Nat.cast_nonneg (α:=ℝ) q)
  have h1 := mul_le_mul_of_nonneg_right rr.2.le (Nat.cast_nonneg (α:=ℝ) q)
  unfold w ramp
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

end Blocks
