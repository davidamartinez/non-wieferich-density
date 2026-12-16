module
public import FermatInput
@[expose] public section
namespace Blocks
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def J (a l h : ℤ) := (Ioc l h).filter (fun j => j%2 = a%2)
@[simp] lemma memJ {a l h j : ℤ} : j ∈ J a l h ↔ (l < j ∧ j ≤ h) ∧ j%2=a%2 := by
  simp [J]
def S (p : ℕ) := J 0 (↑(p/3 : ℕ)) (↑(p/2 : ℕ))
def H (p : ℕ) (a : ℤ) : ZMod p := ∑ j ∈ J a (↑(p/3 : ℕ)) (↑(p/2 : ℕ)), (j : ZMod p)⁻¹

lemma evenH (hp : 7 ≤ p) (hw : IsWief p) (a : ℤ) : H p a = H p 0 := by
  let l : ℤ := ↑(p/3 : ℕ)
  let h : ℤ := ↑(p/2 : ℕ)
  have interval (u v : ℕ) (hu : u ≤ v) :
      (∑ i ∈ Ioc u v, (i : ZMod p)⁻¹) = fqH v - fqH u := by
    unfold fqH
    rw [← Finset.sum_Ioc_consecutive (fun i : ℕ => (i : ZMod p)⁻¹) (Nat.zero_le u) hu]
    abel
  have full : (∑ j ∈ Ioc l h, (j : ZMod p)⁻¹) = (fqH (p/2) : ZMod p) - fqH (p/3) := by
    rw [← interval _ _ (by omega)]
    apply sum_bij' (fun j _ => j.toNat) (fun (i : ℕ) _ => (i : ℤ)) <;>
      simp [l,h] <;> intros <;> try omega
    next j hl hh => rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have half : 2 * H p 0 = (fqH (p/4) : ZMod p) - fqH (p/6) := by
    unfold H
    rw [← interval _ _ (by omega), mul_sum]
    apply sum_bij' (fun j _ => j.toNat/2) (fun (i : ℕ) _ => 2*(i : ℤ))
    all_goals simp only [memJ, mem_Ioc]; intros
    all_goals try omega
    next j hj =>
      have he : j = 2 * ((j.toNat/2 : ℕ) : ℤ) := by omega
      generalize hq : j.toNat / 2 = q at *
      rw [he]
      push_cast
      have ht : (2 : ZMod p) ≠ 0 := by exact_mod_cast fq_natCast_ne_zero p 2 (by decide) (by omega)
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  rw [fq_half p hp hw, fq_third p hp hw, ← half] at full
  by_cases ha : a%2=0
  · simp [H,J,ha]
  have eq : J a l h = (Ioc l h).filter (fun j => ¬ j%2=(0:ℤ)%2) := by
    ext; simp; omega
  have sp := sum_filter_add_sum_filter_not (Ioc l h) (fun j => j%2=(0:ℤ)%2)
    (fun j => (j : ZMod p)⁻¹)
  rw [← eq,full] at sp
  change H p 0 + H p a = _ at sp
  rw [two_mul] at sp
  exact add_left_cancel sp

lemma joinJ (a l m h : ℤ) (f : ℤ → ZMod p) (hl : l ≤ m) (hh : m ≤ h) :
    ∑ i ∈ J a l m, f i + ∑ i ∈ J a m h, f i = ∑ i ∈ J a l h, f i := by
  rw [← sum_union (by rw [disjoint_left]; simp; intros; omega)]
  congr 1
  ext; simp; omega

lemma slide (l h a w : ℤ) (hw : w%2=a%2) (f : ℤ → ZMod p) :
    ∑ t ∈ J 0 l h, f (t+w) = ∑ j ∈ J a (l+w) (h+w), f j := by
  apply sum_bij' (fun t _ => t+w) (fun j _ => j-w) <;> simp <;> intros <;> omega
def edge (p : ℕ) (a x : ℤ) (k : ℕ) : ZMod p :=
  ∑ j ∈ J a (x-a) (x+a), ((if x < j then (j:ZMod p) else -j)⁻¹)^k

lemma splitEdge (a x : ℤ) (ha : 0 ≤ a) (k : ℕ) :
    edge p a x k = (∑ j ∈ J a x (x+a), ((j:ZMod p)⁻¹)^k) +
      (-1)^k * ∑ j ∈ J a (x-a) x, ((j:ZMod p)⁻¹)^k := by
  unfold edge
  rw [← joinJ a _ x _ _ (by omega) (by omega), add_comm, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (memJ.mp hj).1.1]
  · refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (not_lt.mpr (memJ.mp hj).1.2), inv_neg, ← mul_pow, neg_one_mul]

def term (F : Type) [Field F] (d i : ℤ) : F := (d:F) / ((|d*i-1| : ℤ) : F)
def strip (F : Type) [Field F] (a d : ℤ) (k : ℕ) : F :=
  ∑ i ∈ J a (-a) a, term F d i ^ k

lemma edgeEq (a d x : ℤ) (k : ℕ) (hd : (d:ZMod p) ≠ 0)
    (hd' : d=2 ∨ d=3)
    (hx : (x%2=0 ∧ (p:ℤ)=d*x+1) ∨ (x%2=1 ∧ (p:ℤ)=d*(x+1)-1)) :
    edge p a x k = strip (ZMod p) a d k := by
  have hp : ((p:ℤ) : ZMod p) = 0 := by simp
  unfold edge strip
  symm
  rcases hx with ⟨he,hx⟩|⟨he,hx⟩
  · rw [hx] at hp
    push_cast at hp
    apply sum_bij' (fun i _ => x+i) (fun j _ => j-x)
    all_goals simp only [memJ]; intros
    all_goals try omega
    next i hi =>
      congr 1
      unfold term
      by_cases h : 0 < i
      · rw [ite_eq_left (by omega), abs_of_pos (by rcases hd' with rfl|rfl <;> omega)]
        push_cast
        rw [show (d:ZMod p)*i-1 = d*(x+(i:ZMod p)) by linear_combination -hp,
            div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      · rw [ite_eq_right (by omega), abs_of_neg (by rcases hd' with rfl|rfl <;> omega)]
        push_cast
        rw [show -((d:ZMod p)*i-1) = d*(-(x+(i:ZMod p))) by linear_combination hp,
            div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  · rw [hx] at hp
    push_cast at hp
    apply sum_bij' (fun i _ => x+1-i) (fun j _ => x+1-j)
    all_goals simp only [memJ]; intros
    all_goals try omega
    next i hi =>
      congr 1
      unfold term
      by_cases h : 0 < i
      · rw [ite_eq_right (by omega), abs_of_pos (by rcases hd' with rfl|rfl <;> omega)]
        push_cast
        rw [show (d:ZMod p)*i-1 = d*(-(x+1-(i:ZMod p))) by linear_combination hp,
            div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      · rw [ite_eq_left (by omega), abs_of_neg (by rcases hd' with rfl|rfl <;> omega)]
        push_cast
        rw [show -((d:ZMod p)*i-1) = d*(x+1-(i:ZMod p)) by linear_combination -hp,
            div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

def D (F : Type) [Field F] (a : ℤ) (k : ℕ) := strip F a 2 k - strip F a 3 k
def O (p : ℕ) (a t : ℤ) (k : ℕ) : ZMod p :=
  (((t:ZMod p)+a)⁻¹)^k - (-1)^k * (((t:ZMod p)-a)⁻¹)^k

lemma shifts (hp : 7 ≤ p) (a : ℤ) (ha : 0 ≤ a) (k : ℕ) :
    ∑ t ∈ S p, O p a t k = D (ZMod p) a k +
      (1-(-1)^k) * ∑ j ∈ J a (↑(p/3 : ℕ)) (↑(p/2 : ℕ)), ((j:ZMod p)⁻¹)^k := by
  let l : ℤ := ↑(p/3 : ℕ)
  let h : ℤ := ↑(p/2 : ℕ)
  have lh : l ≤ h := by unfold l h; omega
  have pm := (Fact.out : p.Prime)
  have po := pm.eq_two_or_odd
  have ht : ¬3 ∣ p := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pm).mp h |>.not_lt (by omega)
  have odd : p%2 = 1 := by omega
  have e2 : edge p a h k = strip (ZMod p) a 2 k := by
    apply edgeEq _ _ _ _ _ (.inl rfl)
    · unfold h; omega
    · exact_mod_cast fq_natCast_ne_zero p 2 (by decide) (by omega)
  have e3 : edge p a l k = strip (ZMod p) a 3 k := by
    apply edgeEq _ _ _ _ _ (.inr rfl)
    · unfold l; omega
    · exact_mod_cast fq_natCast_ne_zero p 3 (by decide) (by omega)
  let f := fun j : ℤ => ((j:ZMod p)⁻¹)^k
  have plus := slide l h a a rfl f
  have minus := slide l h a (-a) (by omega) f
  have eqp := (joinJ a l (l+a) (h+a) f (by omega) (by omega)).trans
    (joinJ a l h (h+a) f lh (by omega)).symm
  have eqm := (joinJ a (l-a) (h-a) h f (by omega) (by omega)).trans
    (joinJ a (l-a) l h f (by omega) lh).symm
  simp only [← sub_eq_add_neg] at minus
  unfold D
  rw [← e2, ← e3, splitEdge _ _ ha, splitEdge _ _ ha]
  simp only [S,O,sum_sub_distrib,← mul_sum, ← Int.cast_add, ← Int.cast_sub]
  change (∑ t ∈ J 0 l h, f (t+a)) - (-1)^k * ∑ t ∈ J 0 l h, f (t-a) = _
  rw [plus,minus]
  dsimp only [l,h,f] at *
  linear_combination eqp - (-1 : ZMod p)^k * eqm
end
end Blocks
