module
public import Reduction
@[expose] public section
noncomputable section
namespace Blocks
open Finset
variable {p : ℕ} [Fact p.Prime]
lemma posS {a : ℤ} (ha : a ∈ S p) : 0<a ∧ 2*a<p := by
  rw [inS] at ha; omega

lemma redCoeff {a b : ℤ} (ha : 0<a ∧ 2*a<p) (hb : 0<b ∧ 2*b<p) (hne : a≠b) :
    Red (coeff ℚ a b) (coeff (ZMod p) a b) := by
  obtain ⟨x,y⟩ := units ha hb hne
  have two : Red 2 (2:ZMod p) := by simpa using Red.int (p:=p) 2
  exact (two.mul (Red.int a)).div (((Red.int b).add (Red.int a)).mul
    ((Red.int b).sub (Red.int a))) (mul_ne_zero x y)

lemma regZero (hp : 7 ≤ p) {a : ℤ} (ha : Good p a) :
    Red ((p:ℚ)*D ℚ a 1) (0:ZMod p) := by
  simpa using (Red.int (p:=p) p).mul (redD hp ha 1)

lemma poleOne (hp : 7 ≤ p) {a : ℤ} (ha : a ∈ S p) :
    Red ((p:ℚ)*D ℚ a 1) (-3:ZMod p) := by
  simpa using poleD hp ha (by decide : 1 ≠ (0:ℕ))

theorem gg (hp : 7 ≤ p) (hw : IsWief p) {a b : ℤ} (ha : Good p a) (hb : Good p b) :
    Red (K ℚ a b) (∑ t ∈ S p, E p a t * O p b t 1) := by
  rw [← regular hp hw ha hb]
  unfold K
  split
  · exact redD hp ha 2
  next h => exact (redCoeff ha.1 hb.1 h).mul ((redD hp ha 1).sub (redD hp hb 1))

theorem gb (hp : 7 ≤ p) {a b : ℤ} (ha : Good p a) (hb : b ∈ S p) :
    Red ((p:ℚ)*K ℚ a b) (E p a b * (-3)) := by
  have h : a ≠ b := by rintro rfl; exact ha.2 hb
  obtain ⟨u,v⟩ := units ha.1 (posS hb) h
  have rr := (redCoeff ha.1 (posS hb) h).mul ((regZero hp ha).sub (poleOne hp hb))
  rw [K,ite_eq_right h, mul_left_comm, mul_sub]
  convert rr using 1
  unfold E coeff
  field_simp
  ring

theorem bg (hp : 7 ≤ p) {a b : ℤ} (ha : a ∈ S p) (hb : Good p b) :
    Red ((p:ℚ)*K ℚ a b) (3 * O p b a 1) := by
  have h : a ≠ b := by rintro rfl; exact hb.2 ha
  obtain ⟨u,v⟩ := units hb.1 (posS ha) h.symm
  have rr := (redCoeff (posS ha) hb.1 h).mul ((poleOne hp ha).sub (regZero hp hb))
  rw [K,ite_eq_right h, mul_left_comm, mul_sub]
  convert rr using 1
  unfold O coeff
  rw [add_comm (b:ZMod p),← neg_sub (a:ZMod p) b]
  simp only [pow_one]
  field_simp
  ring

theorem bb (hp : 7 ≤ p) {a b : ℤ} (ha : a ∈ S p) (hb : b ∈ S p) :
    Red ((p:ℚ)^2*K ℚ a b) (if a=b then (-9:ZMod p) else 0) := by
  unfold K
  split
  · have H := poleD hp ha (by decide : 2 ≠ (0:ℕ))
    norm_num at H
    exact H
  next h =>
    have rr := (redCoeff (posS ha) (posS hb) h).mul ((poleOne hp ha).sub (poleOne hp hb))
    have r := (Red.int (p:=p) p).mul rr
    rw [sq,mul_assoc,mul_left_comm (p:ℚ) (coeff ℚ a b),mul_sub]
    simpa using r

-- Rational matrix with the minimal row and column factors at this prime.
def scale (p : ℕ) (a : ℤ) : ℚ := if a ∈ S p then p else 1
def R (p : ℕ) (a b : ℤ) := (scale p a * scale p b) * K ℚ a b

variable {G B : Type} [Fintype G] [Fintype B] [DecidableEq B]

theorem rank_scaled (hp : 7 ≤ p) (hw : IsWief p) (g : G → ℤ) (b : B ↪ ↥(S p))
    (hg : ∀ i, Good p (g i))
    (A : Matrix (G ⊕ B) (G ⊕ B) (ZMod p))
    (hr : ∀ i j, Red (R p (Sum.elim g (fun z => (b z).val) i)
      (Sum.elim g (fun z => (b z).val) j)) (A i j)) :
    A.rank ≤ (S p).card := by
  rw [← Fintype.card_coe]
  apply SquareAudit.square_rank A
    (Matrix.of fun i t => E p (g i) t.val)
    (Matrix.of fun i t => O p (g i) t.val 1) b
  · intro i j
    have r := hr (.inl i) (.inl j)
    simp only [ite_false,Sum.elim_inl,R,scale,(hg i).2,(hg j).2,one_mul] at r
    rw [r.unique (gg hp hw (hg i) (hg j))]
    exact (Finset.sum_attach (S p) (fun t => E p (g i) t * O p (g j) t 1)).symm
  · intro i j
    have r := hr (.inl i) (.inr j)
    simp only [ite_true,ite_false,Sum.elim_inl,Sum.elim_inr,R,scale,(hg i).2,(b j).property,one_mul] at r
    exact r.unique (gb hp (hg i) (b j).property)
  · intro i j
    have r := hr (.inr i) (.inl j)
    simp only [ite_true,ite_false,Sum.elim_inl,Sum.elim_inr,R,scale,(hg j).2,(b i).property,mul_one] at r
    exact r.unique (bg hp (b i).property (hg j))
  · intro i j
    have r := hr (.inr i) (.inr j)
    simp only [ite_true,Sum.elim_inr,R,scale,(b i).property,(b j).property,← sq] at r
    rw [r.unique (bb hp (b i).property (b j).property)]
    simp
#print axioms gg
#print axioms gb
#print axioms bg
#print axioms bb
#print axioms rank_scaled
end Blocks
