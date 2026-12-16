module
public import Shift
@[expose] public section
noncomputable section
namespace Blocks
open Finset
variable {p : ℕ} [Fact p.Prime]

def Good (p : ℕ) (a : ℤ) := (0 < a ∧ 2*a < p) ∧ a ∉ S p
def E (p : ℕ) (a t : ℤ) : ZMod p := ((t:ZMod p)+a)⁻¹ - ((t:ZMod p)-a)⁻¹
def coeff (F : Type) [Field F] (a b : ℤ) : F :=
  (2*(a:F))/(((b:F)+a)*(b-a))
def K (F : Type) [Field F] (a b : ℤ) : F :=
  if a=b then D F a 2 else coeff F a b * (D F a 1 - D F b 1)

lemma smallNZ (z : ℤ) (hz : 0 < z) (hu : z < p) : (z : ZMod p) ≠ 0 := by
  have he := fq_natCast_ne_zero p z.toNat (by omega) (by omega)
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg hz.le] at he

lemma units {a b : ℤ} (ha : 0<a ∧ 2*a<p) (hb : 0<b ∧ 2*b<p) (hne : a ≠ b) :
    (b:ZMod p)+a ≠ 0 ∧ (b:ZMod p)-a ≠ 0 := by
  rw [← Int.cast_add,← Int.cast_sub]
  refine ⟨smallNZ _ (by omega) (by omega),?_⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact smallNZ _ (by omega) (by omega)
  · have hh := smallNZ (p:=p) (a-b) (by omega) (by omega)
    rw [← neg_sub, Int.cast_neg]
    exact neg_ne_zero.mpr hh

lemma inS {a : ℤ} : a ∈ S p ↔ (a%2=0 ∧ (p:ℤ)<3*a ∧ 2*a<p) := by
  have ho := (Fact.out : p.Prime).eq_two_or_odd
  simp [S]; omega

lemma regular (hp : 7 ≤ p) (hw : IsWief p) {a b : ℤ} (ha : Good p a) (hb : Good p b) :
    K (ZMod p) a b = ∑ t ∈ S p, E p a t * O p b t 1 := by
  unfold K
  split
  next he =>
    subst b
    have H := shifts hp a ha.1.1.le 2
    norm_num at H
    rw [← H]
    apply sum_congr rfl
    intro t _
    unfold E O
    ring
  next hne =>
    have H (u : ℤ) (hu : Good p u) :
        ∑ t ∈ S p, O p u t 1 = D (ZMod p) u 1 + (1-(-1)^1)*H p 0 := by
      rw [shifts hp u hu.1.1.le,← evenH hp hw u]
      simp [Blocks.H]
    have hD : D (ZMod p) a 1 - D (ZMod p) b 1 =
        ∑ t ∈ S p, (O p a t 1 - O p b t 1) := by
      rw [sum_sub_distrib,H a ha,H b hb]; ring
    rw [hD,mul_sum]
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
end Blocks
