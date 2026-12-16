/- Extends Bachmann's Fermat.lean via FermatInput.lean (Apache-2.0, see NOTICE).
Retain the quotient instead of assuming it vanishes. -/
module
public import Anchor
@[expose] public section
noncomputable section
namespace Blocks
open Finset
def Q (p : ℕ) : ZMod p := ↑((2^(p-1)-1)/p : ℕ)
theorem quotSum (p : ℕ) [Fact p.Prime] (k : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < k * i ∧ k * i < p) :
    ∑ i ∈ s, (-1 : ZMod p) ^ (k * i - 1) * ((k * i : ℕ) : ZMod p)⁻¹ = ↑((∑ i ∈ s, Nat.choose p (k*i))/p : ℕ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : ∑ i ∈ s, Nat.choose p (k * i) = p * ∑ i ∈ s, (Nat.choose p (k * i) / p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Nat.mul_div_cancel' (hp.dvd_choose_self (hs i hi).1.ne' (hs i hi).2)).symm
  rw [h1,Nat.mul_div_cancel_left _ hp.pos,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fq_quot p (k * i) (hs i hi).1 (hs i hi).2]
theorem halfQ (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    (fqH (p / 2) : ZMod p) - fqH (p / 4) = Q p := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have hsum : ∑ i ∈ Ioc 0 (p / 2), Nat.choose p (1 * i) = 2 ^ (p - 1) - 1 := by
    have := Nat.sum_range_choose_halfway (p / 2)
    rw [show 2 * (p / 2) + 1 = p by omega, fq_range_eq, Nat.choose_zero_right] at this
    have e : (4 : ℕ) ^ (p / 2) = 2 ^ (p - 1) := by
      rw [show p - 1 = 2 * (p / 2) by omega, pow_mul]; norm_num
    simp only [one_mul]
    omega
  have hT := quotSum p 1 (Ioc 0 (p / 2)) (fun i hi => by
    simp only [Finset.mem_Ioc] at hi; omega)
  rw [hsum] at hT
  simp only [one_mul] at hT
  rw [fq_alt h2, Nat.div_div_eq_div_mul] at hT
  exact hT
theorem thirdQ (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    (fqH (p / 3) : ZMod p) - fqH (p / 6) = 2 * Q p := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have h2F : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have h3F : (3 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 3 (by norm_num) (by omega)
    exact_mod_cast this
  have hf := fq_three_filter p h6
  rw [fq_range_eq, mul_zero, Nat.choose_zero_right] at hf
  set S := ∑ i ∈ Ioc 0 (p / 3), Nat.choose p (3 * i) with hS
  have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3S : 3 * S = 2 * (2 ^ (p - 1) - 1) := by
    rw [hpow] at hf
    omega
  have hd : p ∣ S := by
    apply dvd_sum
    intro i hi
    simp only [mem_Ioc] at hi
    exact hp.dvd_choose_self (by omega) (by omega)
  have ht : p ∣ 2 ^ (p - 1) - 1 := by
    apply (hp.dvd_mul.mp (h3S ▸ (dvd_mul_of_dvd_right hd 3) : p ∣ 2 * (2 ^ (p - 1) - 1))).resolve_left
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hc : 3 * (S/p) = 2 * ((2^(p-1)-1)/p) := by
    rw [← Nat.mul_div_assoc _ hd,← Nat.mul_div_assoc _ ht,h3S]
  have hT := quotSum p 3 (Ioc 0 (p / 3)) (fun i hi => by
    simp only [Finset.mem_Ioc] at hi; omega)
  have hterm : ∀ i ∈ Ioc 0 (p / 3), (-1 : ZMod p) ^ (3 * i - 1) * ((3 * i : ℕ) : ZMod p)⁻¹ =
      (3 : ZMod p)⁻¹ * ((-1 : ZMod p) ^ (i - 1) * (i : ZMod p)⁻¹) := by
    intro i hi
    simp only [Finset.mem_Ioc] at hi
    rw [show 3 * i - 1 = (i - 1) + 2 * i by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
    push_cast
    rw [mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, fq_alt h2F, Nat.div_div_eq_div_mul] at hT
  rw [← mul_right_inj' h3F, ← mul_assoc, mul_inv_cancel₀ h3F, one_mul] at hT
  rw [hT]
  have hh := congrArg (fun n : ℕ => (n : ZMod p)) hc
  simpa [Q,hS] using hh

variable {p : ℕ} [Fact p.Prime]
lemma parityQ (hp : 7 ≤ p) : H p 1 - H p 2 = -Q p := by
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
  have eq : J 1 l h = (Ioc l h).filter (fun j => ¬ j%2=(0:ℤ)%2) := by
    ext; simp
  have sp := sum_filter_add_sum_filter_not (Ioc l h) (fun j => j%2=(0:ℤ)%2)
    (fun j => (j : ZMod p)⁻¹)
  rw [← eq,full] at sp
  change H p 0 + H p 1 = _ at sp
  have he : H p 2 = H p 0 := by simp [H,J]
  rw [he]
  have h2 := halfQ p hp
  have h3 := thirdQ p hp
  linear_combination sp - half + h2 - h3
lemma entryQ (hp : 7 ≤ p) {a b : ℤ} (ha : Good p a) (hb : Good p b) :
    K (ZMod p) a b = (∑ t ∈ S p, E p a t * O p b t 1) - coeff (ZMod p) a b * (2 * (H p a - H p b)) := by
  unfold K
  split
  next he =>
    subst b
    rw [sub_self,mul_zero,mul_zero,sub_zero]
    have H := shifts hp a ha.1.1.le 2
    norm_num at H
    rw [← H]
    apply sum_congr rfl
    intro t _
    unfold E O
    ring
  next hne =>
    have H (u : ℤ) (hu : Good p u) :
        ∑ t ∈ S p, O p u t 1 = D (ZMod p) u 1 + (1-(-1)^1)*Blocks.H p u := by
      rw [shifts hp u hu.1.1.le]
      simp [Blocks.H]
    have hD : D (ZMod p) a 1 - D (ZMod p) b 1 =
        (∑ t ∈ S p, (O p a t 1 - O p b t 1)) - 2 * (Blocks.H p a - Blocks.H p b) := by
      rw [sum_sub_distrib,H a ha,H b hb]; ring
    rw [hD,mul_sub,mul_sum]
    congr 1
    apply sum_congr rfl
    intro t ht
    have htb := inS.mp ht
    have ht' : 0 < t ∧ 2*t<p := by omega
    obtain ⟨u,v⟩ := units ha.1 ht' (by rintro rfl; exact ha.2 ht)
    obtain ⟨w,z⟩ := units hb.1 ht' (by rintro rfl; exact hb.2 ht)
    obtain ⟨x,y⟩ := units ha.1 hb.1 hne
    unfold E O coeff
    simp only [pow_one]
    field_simp
    ring

lemma quotientZero (hp : 7 ≤ p) : Q p = 0 ↔ IsWief p := by
  have hh := (Fact.out : p.Prime)
  have hd : p ∣ 2^(p-1)-1 := by
    have hu : 1 ≤ 2^(p-1) := Nat.one_le_pow _ _ (by decide)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hu,Nat.cast_one,Nat.cast_pow,sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one (fq_natCast_ne_zero p 2 (by decide) (by omega))
  rw [Q, ZMod.natCast_eq_zero_iff,IsWief,pow_two,← Nat.dvd_div_iff_mul_dvd hd]

lemma border {T : Type} [Fintype T] [DecidableEq T] (hp : 7 ≤ p)
    (M : Matrix (Option T) (Option T) (ZMod p)) (e o : T → ZMod p) (c : ZMod p)
    (h00 : M none none = (∑ t, e t * o t) + c)
    (h01 : ∀ t, M none (some t) = e t * (-3))
    (h10 : ∀ t, M (some t) none = 3 * o t)
    (h11 : ∀ t u, M (some t) (some u) = if t=u then -9 else 0)
    (hc : c ≠ 0) : M.det ≠ 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast fq_natCast_ne_zero p 3 (by decide) (by omega)
  intro h
  obtain ⟨v,hv,he⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have eq (j : Option T) : v none * M none j + ∑ t, v (some t) * M (some t) j = 0 := by
    have H := congrFun he j
    change ∑ i, v i * M i j = 0 at H
    rwa [Fintype.sum_option] at H
  have rel (t : T) : 3 * v (some t) = -(v none * e t) := by
    have E := eq (some t)
    simp [h01,h11,mul_ite] at E
    apply mul_left_cancel₀ h3
    linear_combination -E
  have E := eq none
  rw [h00,mul_add,mul_sum,add_right_comm] at E
  have cancel : (∑ t, v none * (e t * o t)) + ∑ t, v (some t) * M (some t) none = 0 := by
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro t _
    rw [h10]
    linear_combination o t * rel t
  rw [cancel,zero_add] at E
  have hz := (mul_eq_zero.mp E).resolve_right hc
  apply hv
  funext i
  cases i with
  | none => exact hz
  | some t =>
    have H := rel t
    rw [hz,zero_mul,neg_zero] at H
    exact (mul_eq_zero.mp H).resolve_left h3

def halfSet (p : ℕ) := (Ioc (0:ℤ) (↑((p-1)/2 : ℕ)))
lemma halfMem {a : ℤ} : a ∈ halfSet p ↔ 0<a ∧ 2*a<p := by
  have ho := (Fact.out : p.Prime).eq_two_or_odd
  simp [halfSet]; omega

lemma ordinaryRed (hp : 7 ≤ p) {a b : ℤ} (ha : Good p a) (hb : Good p b) :
    Red (K ℚ a b) (K (ZMod p) a b) := by
  unfold K
  split
  · exact redD hp ha 2
  next h => exact (redCoeff ha.1 hb.1 h).mul ((redD hp ha 1).sub (redD hp hb 1))

theorem rankCriterion (hp : 7 ≤ p)
    (A : Matrix ↥(halfSet p) ↥(halfSet p) (ZMod p))
    (hr : ∀ i j, Red (R p i.val j.val) (A i j)) :
    A.rank ≤ p/4-p/6 ↔ IsWief p := by
  classical
  rw [← cardS (p:=p)]
  constructor
  · intro h
    by_contra hn
    have h1 : Good p 1 := by simp [Good,inS]; omega
    have h2 : Good p 2 := by simp [Good,inS]; omega
    let a : ↥(halfSet p) := ⟨1,halfMem.mpr h1.1⟩
    let b : ↥(halfSet p) := ⟨2,halfMem.mpr h2.1⟩
    let u : ↥(S p) → ↥(halfSet p) := fun t => ⟨t.val,halfMem.mpr (posS t.property)⟩
    let M := A.submatrix (Option.elim · a u) (Option.elim · b u)
    have hM : M.det ≠ 0 := by
      apply border hp M (fun t => E p 1 t.val) (fun t => O p 2 t.val 1)
        (coeff (ZMod p) 1 2 * (2 * Q p))
      · change A a b = _
        have r := hr a b
        change Red (R p 1 2) (A a b) at r
        simp only [R,scale,h1.2,h2.2,ite_false,one_mul] at r
        rw [r.unique (ordinaryRed hp h1 h2),entryQ hp h1 h2,parityQ hp,← sum_attach]
        rw [mul_neg,mul_neg,sub_neg_eq_add]
        rfl
      · intro t
        have r := hr a (u t)
        change Red (R p 1 t.val) (A a (u t)) at r
        simp only [R,scale,h1.2,t.property,ite_false,ite_true,one_mul] at r
        exact r.unique (gb hp h1 t.property)
      · intro t
        have r := hr (u t) b
        change Red (R p t.val 2) (A (u t) b) at r
        simp only [R,scale,h2.2,t.property,ite_false,ite_true,mul_one] at r
        exact r.unique (bg hp t.property h2)
      · intro t z
        have r := hr (u t) (u z)
        change Red (R p t.val z.val) (A (u t) (u z)) at r
        simp only [R,scale,t.property,z.property,ite_true,← sq] at r
        have hh := r.unique (bb hp t.property z.property)
        change A (u t) (u z) = _
        by_cases he : t = z
        · subst z; simpa using hh
        · have hv : t.val ≠ z.val := fun h => he (Subtype.ext h)
          simpa [he,hv] using hh
      · have ht : (2 : ZMod p) ≠ 0 := by exact_mod_cast fq_natCast_ne_zero p 2 (by decide) (by omega)
        obtain ⟨x,y⟩ := units h1.1 h2.1 (by decide)
        exact mul_ne_zero (div_ne_zero (mul_ne_zero ht (smallNZ 1 (by decide) (by omega)))
          (mul_ne_zero x y)) (mul_ne_zero ht (mt (quotientZero hp).mp hn))
    have hb : M.rank ≤ (S p).card := (A.rank_submatrix_le _ _).trans h
    rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))] at hb
    simp at hb
  · intro hw
    obtain ⟨B,hB,hk⟩ := square hp hw (fun i : ↥(halfSet p) => i.val) (fun i => halfMem.mp i.property)
    have he : A = B := by ext i j; exact (hr i j).unique (hB i j)
    rwa [he]

#print axioms rankCriterion

theorem rankWitness (hp : 7 ≤ p) :
    ∃ A : Matrix ↥(halfSet p) ↥(halfSet p) (ZMod p),
      (∀ i j, Red (R p i.val j.val) (A i j)) ∧
      (A.rank ≤ p/4-p/6 ↔ IsWief p) := by
  have hex (i j : ↥(halfSet p)) : ∃ x : ZMod p, Red (R p i.val j.val) x := by
    have hi := halfMem.mp i.property
    have hj := halfMem.mp j.property
    by_cases h : i.val ∈ S p <;> by_cases k : j.val ∈ S p
    · exact ⟨_, by simpa [R,scale,h,k,sq] using bb hp h k⟩
    · exact ⟨_, by simpa [R,scale,h,k] using bg hp h ⟨hj,k⟩⟩
    · exact ⟨_, by simpa [R,scale,h,k] using gb hp ⟨hi,h⟩ k⟩
    · exact ⟨_, by simpa [R,scale,h,k] using ordinaryRed hp ⟨hi,h⟩ ⟨hj,k⟩⟩
  let A := Matrix.of fun i j => (hex i j).choose
  have hr : ∀ i j, Red (R p i.val j.val) (A i j) := fun i j => (hex i j).choose_spec
  exact ⟨A,hr,rankCriterion hp A hr⟩

#print axioms rankWitness
end Blocks
