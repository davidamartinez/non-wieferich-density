module
public import FourBlocks
public import PoleAudit
@[expose] public section
noncomputable section
namespace Blocks
open Finset
variable {p : ℕ} [Fact p.Prime]

def X (p : ℕ) (a t : ℤ) : ZMod p :=
  if a ∈ S p then (if t=a then 3 else 0) else E p a t
def Y (p : ℕ) (a t : ℤ) : ZMod p :=
  if a ∈ S p then (if t=a then -3 else 0) else O p a t 1

theorem identity (hp : 7 ≤ p) (hw : IsWief p) {a b : ℤ}
    (ha : 0<a ∧ 2*a<p) (hb : 0<b ∧ 2*b<p) :
    Red (R p a b) (∑ t ∈ S p, X p a t * Y p b t) := by
  by_cases ia : a ∈ S p <;> by_cases ib : b ∈ S p
  · have H := bb hp ia ib
    by_cases h : a=b
    · subst b
      norm_num [R,X,Y,scale,ia,ite_mul,mul_ite,sq] at H ⊢
      exact H
    · simpa [R,X,Y,scale,ia,ib,ite_mul,h,Ne.symm h,sq] using H
  · simpa [R,X,Y,scale,ia,ib,ite_mul] using bg hp ia ⟨hb,ib⟩
  · simpa [R,X,Y,scale,ia,ib,mul_ite] using gb hp ⟨ha,ia⟩ ib
  · simpa [R,X,Y,scale,ia,ib] using gg hp hw ⟨ha,ia⟩ ⟨hb,ib⟩

theorem square (hp : 7 ≤ p) (hw : IsWief p) {I : Type} [Fintype I] (a : I → ℤ)
    (ha : ∀ i, 0<a i ∧ 2*a i<p) :
    ∃ A : Matrix I I (ZMod p), (∀ i j, Red (R p (a i) (a j)) (A i j)) ∧ A.rank ≤ (S p).card := by
  let U : Matrix I ↥(S p) (ZMod p) := Matrix.of fun i t => X p (a i) t.val
  let V : Matrix ↥(S p) I (ZMod p) := Matrix.of fun t j => Y p (a j) t.val
  refine ⟨U*V,?_,(Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans ?_)⟩
  · intro i j
    rw [Matrix.mul_apply]
    have H := identity hp hw (ha i) (ha j)
    rw [← sum_attach] at H
    exact H
  · simp

theorem cardS : (S p).card = p/4-p/6 := by
  rw [← Nat.card_Ioc]
  have ho := (Fact.out : p.Prime).eq_two_or_odd
  apply card_bij' (fun j _ => j.toNat/2) (fun (i : ℕ) _ => 2*(i:ℤ)) <;>
    simp only [inS,mem_Ioc] <;> intros <;> omega

lemma extend {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
    (s : Finset I) (A : Matrix I I (ZMod p)) (U : Matrix I T (ZMod p)) (V : Matrix T I (ZMod p))
    (ok : ∀ i j, i ∉ s → j ∉ s → A i j = (U*V) i j) :
    A.rank ≤ Fintype.card T + 2*s.card := by
  let W := A - U*V
  let P : Matrix I (T ⊕ ↥s ⊕ ↥s) (ZMod p) :=
    Matrix.of fun i => Sum.elim (fun t => U i t)
      (Sum.elim (fun z => if i=z.val then 1 else 0)
        (fun z => if i ∈ s then 0 else W i z.val))
  let Q : Matrix (T ⊕ ↥s ⊕ ↥s) I (ZMod p) :=
    Matrix.of fun z j => Sum.elim (fun t => V t j)
      (Sum.elim (fun z => W z.val j) (fun z => if j=z.val then 1 else 0)) z
  have sel (x : I) (f : I → ZMod p) :
      (∑ z : ↥s, if x=z.val then f z.val else 0) = if x ∈ s then f x else 0 := by
    change (∑ z ∈ s.attach, if x=z.val then f z.val else 0) = _
    rw [sum_attach s (fun z => if x=z then f z else 0)]
    simp
  have hh : A = P*Q := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [P,Q,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,ite_mul,mul_ite,
      zero_mul,one_mul,mul_one,mul_zero]
    rw [sel i (fun z => W z j)]
    by_cases hi : i ∈ s
    · simp [hi, ← Matrix.mul_apply,W]
    · simp only [hi,ite_false]
      rw [sel j (fun z => W i z)]
      by_cases hj : j ∈ s
      · simp [hj,← Matrix.mul_apply,W]
      · simp [hj,← Matrix.mul_apply,ok i j hi hj]
  rw [hh]
  refine (Matrix.rank_mul_le_left P Q).trans (P.rank_le_card_width.trans ?_)
  simp [two_mul]

def idx {m : ℕ} (i : Fin (m)) : ℤ := (i.val:ℤ)+1

theorem fullRank (hp : 7 ≤ p) (hw : IsWief p) (m : ℕ)
    (A : Matrix (Fin (m)) (Fin (m)) (ZMod p)) (l : Fin (m) → ZMod p)
    (ok : ∀ i j, 2*idx i < p → 2*idx j < p → ∀ x : ZMod p,
      Red (R p (idx i) (idx j)) x → A i j = l i * x * l j) :
    A.rank ≤ p/4-p/6 + 2*(m - min (m) (p/2)) := by
  let s := univ.filter (fun i : Fin (m) => p/2 ≤ i.val)
  have ho := (Fact.out : p.Prime).eq_two_or_odd
  let U : Matrix (Fin (m)) ↥(S p) (ZMod p) := Matrix.of fun i t => l i * X p (idx i) t.val
  let V : Matrix ↥(S p) (Fin (m)) (ZMod p) := Matrix.of fun t j => Y p (idx j) t.val * l j
  have sz : s.card = m - min (m) (p/2) := by
    rw [show m - min (m) (p/2) = m-p/2 by omega,← Nat.card_Ico]
    apply card_bij (fun i _ => i.val)
    · simp [s]
    · exact fun i _ j _ h => Fin.ext h
    · intro b hb
      rw [mem_Ico] at hb
      exact ⟨⟨b,hb.2⟩,by simp [s,hb.1],rfl⟩
  rw [← sz,← cardS (p:=p),← Fintype.card_coe]
  apply extend s A U V
  intro i j hi hj
  simp [s] at hi hj
  have ha : 0 < idx i ∧ 2*idx i<p := by unfold idx; omega
  have hb : 0 < idx j ∧ 2*idx j<p := by unfold idx; omega
  have H := identity hp hw ha hb
  rw [← sum_attach] at H
  rw [ok i j ha.2 hb.2 _ H, Matrix.mul_apply, mul_sum,sum_mul]
  apply sum_congr rfl
  intro t _
  simp [U,V,mul_assoc]
#print axioms identity
#print axioms square
#print axioms fullRank
end Blocks
