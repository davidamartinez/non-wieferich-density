module
public import Converse
public import Mathlib.Data.Matrix.Block
@[expose] public section
noncomputable section
namespace Blocks
open Finset Matrix
variable {p : ℕ} [Fact p.Prime]

def delta (p : ℕ) [Fact p.Prime] (a b : ℤ) : ZMod p :=
  -(coeff (ZMod p) a b * (2 * (H p a - H p b)))

omit [Fact p.Prime] in
lemma sameH {a b : ℤ} (he : a%2=b%2) : H p a = H p b := by
  simp [H,J,he]

lemma deltaZero {a b : ℤ} (he : a%2=b%2) : delta p a b = 0 := by
  simp [delta,sameH (p:=p) he]

lemma deltaDet (hp : 7 ≤ p) {k : ℕ} (a b : Fin k → ℤ)
    (ha : ∀ i, Good p (a i)) (hb : ∀ i, Good p (b i))
    (ia : Function.Injective a) (ib : Function.Injective b)
    (pa : ∀ i j, a i % 2 ≠ b j % 2)
    (hq : ∀ _ : Fin k, Q p ≠ 0) :
    (Matrix.of fun i j => delta p (a i) (b j)).det ≠ 0 := by
  have two : (2 : ZMod p) ≠ 0 := by exact_mod_cast fq_natCast_ne_zero p 2 (by decide) (by omega)
  apply cauchyDet _ (fun i => (a i : ZMod p)^2) (fun j => (b j : ZMod p)^2)
    (fun i => -(2 * (a i : ZMod p) * (2 * (H p (a i) - H p (b i))))) (fun _ => 1)
  · exact fun i j h => ia (sqinj (ha i).1 (ha j).1 h)
  · exact fun i j h => ib (sqinj (hb i).1 (hb j).1 h)
  · intro i
    have hu := (ha i).1
    have nz : H p (a i) - H p (b i) ≠ 0 := by
      have hh := pa i i
      by_cases h : a i % 2 = 1
      · rw [sameH (a:=a i) (b:=1) (by omega),sameH (a:=b i) (b:=2) (by omega),parityQ hp]
        exact neg_ne_zero.mpr (hq i)
      · rw [← neg_sub,sameH (a:=b i) (b:=1) (by omega),sameH (a:=a i) (b:=2) (by omega),parityQ hp,neg_neg]
        exact hq i
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two (smallNZ _ hu.1 (by omega))) (mul_ne_zero two nz))
  · exact fun _ => one_ne_zero
  · intro i j
    have h := pa i j
    have h' := pa i i
    obtain ⟨x,y⟩ := units (ha i).1 (hb j).1 (by omega)
    rw [Matrix.of_apply,delta,coeff,sameH (a:=b j) (b:=b i) (by omega),sq_sub_sq]
    field_simp

lemma factored {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    (hp : 7 ≤ p) (C : Matrix I I (ZMod p)) (U : Matrix I T (ZMod p))
    (V : Matrix T I (ZMod p)) (hc : C.det ≠ 0) :
    (fromBlocks (C + U*V) ((-3 : ZMod p) • U) ((3 : ZMod p) • V)
      ((-9 : ZMod p) • (1 : Matrix T T (ZMod p)))).det ≠ 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast fq_natCast_ne_zero p 3 (by decide) (by omega)
  have he : fromBlocks (C + U*V) ((-3 : ZMod p) • U) ((3 : ZMod p) • V)
      ((-9 : ZMod p) • (1 : Matrix T T (ZMod p))) =
      fromBlocks C U 0 ((3 : ZMod p) • (1 : Matrix T T (ZMod p))) *
      fromBlocks (1 : Matrix I I (ZMod p)) 0 V ((-3 : ZMod p) • (1 : Matrix T T (ZMod p))) := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one,Matrix.mul_zero,zero_add,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,smul_smul]
    norm_num
  rw [he,det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_smul,det_smul,det_one,det_one]
  exact mul_ne_zero (mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ h3) one_ne_zero))
    (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h3)) one_ne_zero))

lemma minorBound {I : Type} [Fintype I] [DecidableEq I] (hp : 7 ≤ p)
    (A : Matrix ↥(halfSet p) ↥(halfSet p) (ZMod p))
    (hr : ∀ i j, Red (R p i.val j.val) (A i j))
    (a b : I → ℤ) (ha : ∀ i, Good p (a i)) (hb : ∀ i, Good p (b i))
    (hc : (Matrix.of fun i j => delta p (a i) (b j)).det ≠ 0) :
    Fintype.card I + (S p).card ≤ A.rank := by
  let f : I → ↥(halfSet p) := fun i => ⟨a i,halfMem.mpr (ha i).1⟩
  let g : I → ↥(halfSet p) := fun i => ⟨b i,halfMem.mpr (hb i).1⟩
  let u : ↥(S p) → ↥(halfSet p) := fun t => ⟨t.val,halfMem.mpr (posS t.property)⟩
  let B := A.submatrix (Sum.elim f u) (Sum.elim g u)
  let C := Matrix.of fun i j => delta p (a i) (b j)
  let U := Matrix.of fun i (t : ↥(S p)) => E p (a i) t.val
  let V := Matrix.of fun (t : ↥(S p)) j => O p (b j) t.val 1
  have he : B = fromBlocks (C + U*V) ((-3 : ZMod p) • U) ((3 : ZMod p) • V)
      ((-9 : ZMod p) • (1 : Matrix ↥(S p) ↥(S p) (ZMod p))) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have r := hr (f i) (g j)
        change Red (R p (a i) (b j)) (A (f i) (g j)) at r
        simp only [R,scale,(ha i).2,(hb j).2,ite_false,one_mul] at r
        rw [fromBlocks_apply₁₁,Matrix.add_apply,Matrix.mul_apply]
        change A (f i) (g j) = _
        rw [r.unique (ordinaryRed hp (ha i) (hb j)),entryQ hp (ha i) (hb j),
          ← sum_attach,sub_eq_add_neg,add_comm]
        rfl
      | inr t =>
        have r := hr (f i) (u t)
        change Red (R p (a i) t.val) (A (f i) (u t)) at r
        simp only [R,scale,(ha i).2,t.property,ite_false,ite_true,one_mul] at r
        rw [fromBlocks_apply₁₂,Matrix.smul_apply,smul_eq_mul,mul_comm]
        exact r.unique (gb hp (ha i) t.property)
    | inr t =>
      cases j with
      | inl j =>
        have r := hr (u t) (g j)
        change Red (R p t.val (b j)) (A (u t) (g j)) at r
        simp only [R,scale,(hb j).2,t.property,ite_false,ite_true,mul_one] at r
        rw [fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul]
        exact r.unique (bg hp t.property (hb j))
      | inr z =>
        have r := hr (u t) (u z)
        change Red (R p t.val z.val) (A (u t) (u z)) at r
        simp only [R,scale,t.property,z.property,ite_true,← sq] at r
        rw [fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
        change A (u t) (u z) = _
        rw [r.unique (bb hp t.property z.property)]
        by_cases h : t=z
        · subst z; simp
        · have hv : t.val ≠ z.val := fun h' => h (Subtype.ext h')
          simp [h,hv]
  have hB : B.det ≠ 0 := by rw [he]; exact factored hp C U V hc
  have hl : B.rank ≤ A.rank := A.rank_submatrix_le _ _
  rw [Matrix.rank_of_isUnit B ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB))] at hl
  simpa using hl
lemma lowerRank (hp : 7 ≤ p)
    (A : Matrix ↥(halfSet p) ↥(halfSet p) (ZMod p))
    (hr : ∀ i j, Red (R p i.val j.val) (A i j))
    (k : ℕ) (hk : k ≤ p/6) (hq : ∀ _ : Fin k, Q p ≠ 0) :
    (S p).card + 2*k ≤ A.rank := by
  let a : Fin k → ℤ := fun i => 2*(i.val:ℤ)+2
  let b : Fin k → ℤ := fun i => 2*(i.val:ℤ)+1
  have ha (i : Fin k) : Good p (a i) := by
    unfold Good a; rw [inS]; omega
  have hb (i : Fin k) : Good p (b i) := by
    unfold Good b; rw [inS]; omega
  have ia : Function.Injective a := by intro i j h; apply Fin.ext; unfold a at h; omega
  have ib : Function.Injective b := by intro i j h; apply Fin.ext; unfold b at h; omega
  have h₁ := deltaDet hp a b ha hb ia ib (by intros; unfold a b; omega) hq
  have h₂ := deltaDet hp b a hb ha ib ia (by intros; unfold a b; omega) hq
  let x := Sum.elim a b
  let y := Sum.elim b a
  have hx : ∀ i, Good p (x i) := by rintro (i|i); exact ha i; exact hb i
  have hy : ∀ i, Good p (y i) := by rintro (i|i); exact hb i; exact ha i
  have he : (Matrix.of fun i j => delta p (x i) (y j)) =
      fromBlocks (Matrix.of fun i j => delta p (a i) (b j)) 0 0
        (Matrix.of fun i j => delta p (b i) (a j)) := by
    ext i j
    cases i <;> cases j <;> simp only [x,y,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply]
    · apply deltaZero; unfold a; omega
    · apply deltaZero; unfold b; omega
  have h := minorBound hp A hr x y hx hy (by
    rw [he,det_fromBlocks_zero₂₁]; exact mul_ne_zero h₁ h₂)
  simpa [two_mul,add_comm] using h
lemma oddIdentity (hp : 7 ≤ p) {a b : ℤ}
    (ha : 0<a ∧ 2*a<p) (hb : 0<b ∧ 2*b<p)
    (oa : a ∉ S p → a%2=1) (ob : b ∉ S p → b%2=1) :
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
  · have h := ordinaryRed hp ⟨ha,ia⟩ ⟨hb,ib⟩
    rw [entryQ hp ⟨ha,ia⟩ ⟨hb,ib⟩,sameH (p:=p) ((oa ia).trans (ob ib).symm),sub_self,
      mul_zero,mul_zero,sub_zero] at h
    simpa [R,X,Y,scale,ia,ib] using h

lemma upperRank (hp : 7 ≤ p)
    (A : Matrix ↥(halfSet p) ↥(halfSet p) (ZMod p))
    (hr : ∀ i j, Red (R p i.val j.val) (A i j)) :
    A.rank ≤ (S p).card + 2*(p/6) := by
  let s := univ.filter (fun i : ↥(halfSet p) => i.val%2=0 ∧ 3*i.val≤p)
  have size : s.card ≤ p/6 := by
    rw [← Nat.card_Ioc (a:=0) (b:=p/6) |>.trans (Nat.sub_zero _)]
    apply card_le_card_of_injOn (fun i => i.val.toNat / 2)
    · intro i hi
      have hh := halfMem.mp i.property
      simp [s] at hi
      change i.val.toNat / 2 ∈ Ioc 0 (p/6)
      rw [mem_Ioc]; omega
    · intro i hi j hj he
      simp [s] at hi hj
      have hh := halfMem.mp i.property
      have hk := halfMem.mp j.property
      apply Subtype.ext
      change i.val.toNat / 2 = j.val.toNat / 2 at he
      omega
  have odd (i : ↥(halfSet p)) (hi : i ∉ s) (h : i.val ∉ S p) : i.val%2=1 := by
    simp [s] at hi
    rw [inS] at h
    have hh := halfMem.mp i.property
    omega
  let U := Matrix.of fun (i : ↥(halfSet p)) (t : ↥(S p)) => X p i.val t.val
  let V := Matrix.of fun (t : ↥(S p)) (j : ↥(halfSet p)) => Y p j.val t.val
  have ok : ∀ i j, i ∉ s → j ∉ s → A i j = (U*V) i j := by
    intro i j hi hj
    have h := oddIdentity hp (halfMem.mp i.property) (halfMem.mp j.property) (odd i hi) (odd j hj)
    rw [← sum_attach] at h
    rw [Matrix.mul_apply]
    exact (hr i j).unique h
  have h := extend s A U V ok
  rw [Fintype.card_coe] at h
  omega


/-- Exact rank for every reduction of the full locally scaled rational matrix. -/
theorem exactRank (hp : 7 ≤ p)
    (A : Matrix ↥(halfSet p) ↥(halfSet p) (ZMod p))
    (hr : ∀ i j, Red (R p i.val j.val) (A i j)) :
    A.rank = (p/4-p/6) + if p^2 ∣ 2^(p-1)-1 then 0 else 2*(p/6) := by
  split
  next hw =>
    have hu := (rankCriterion hp A hr).mpr hw
    have hl := lowerRank hp A hr 0 (Nat.zero_le _) (fun i => Fin.elim0 i)
    rw [cardS] at hl
    omega
  next hn =>
    have nq : Q p ≠ 0 := mt (quotientZero hp).mp hn
    rw [← cardS (p:=p)]
    exact le_antisymm (upperRank hp A hr) (lowerRank hp A hr (p/6) le_rfl (fun _ => nq))

theorem exactRankWitness (hp : 7 ≤ p) :
    ∃ A : Matrix ↥(halfSet p) ↥(halfSet p) (ZMod p),
      (∀ i j, Red (R p i.val j.val) (A i j)) ∧
      A.rank = (p/4-p/6) + if p^2 ∣ 2^(p-1)-1 then 0 else 2*(p/6) := by
  obtain ⟨A,hr,_⟩ := rankWitness hp
  exact ⟨A,hr,exactRank hp A hr⟩

#print axioms exactRank
#print axioms exactRankWitness
end Blocks
