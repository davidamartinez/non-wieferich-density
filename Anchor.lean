module
public import FiniteBound
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
noncomputable section
namespace Blocks
open Finset Matrix
variable {F : Type*} [Field F]
-- ip1_indep from H. Bachmann, NonWolstenholme/Wieferich/Interp1.lean
-- Apache-2.0, namespace and imports adapted. See LICENSE.
open Polynomial in
lemma ip1_indep {k : ℕ} (β : Fin k → F) (hβ : Function.Injective β)
    (u : Fin k → F) (hu : ∀ a, u a ≠ 0) (c : Fin k → F) (Y : Finset F) (hY : k ≤ Y.card)
    (hz : ∀ y ∈ Y, ∑ a, c a * u a * ∏ b ∈ univ.erase a, (y - β b) = 0) : c = 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · funext i; exact i.elim0
  let D : Fin k → F[X] := fun a => ∏ b ∈ univ.erase a, (Polynomial.X - C (β b))
  let S : F[X] := ∑ a, C (c a * u a) * D a
  have hev : ∀ y, S.eval y = ∑ a, c a * u a * ∏ b ∈ univ.erase a, (y - β b) := by
    intro y; simp [S, D, eval_finsetSum, eval_prod]
  have hDdeg : ∀ a, (D a).natDegree ≤ k - 1 := by
    intro a
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ b ∈ univ.erase a, (Polynomial.X - C (β b)).natDegree ≤ ∑ b ∈ univ.erase a, 1 := by
          apply sum_le_sum; intro b _; exact natDegree_X_sub_C_le _
      _ = k - 1 := by simp [card_erase_of_mem]
  have hSdeg : S.natDegree < k := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) ?_) (by omega)
    intro a _
    exact (natDegree_C_mul_le _ _).trans (hDdeg a)
  have hS0 : S = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' S Y
    (fun y hy => by rw [hev]; exact hz y hy) (by omega)
  funext a
  have h := hev (β a)
  rw [hS0, eval_zero, sum_eq_single a] at h
  · have hD : ∏ b ∈ univ.erase a, (β a - β b) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro b hb
      exact sub_ne_zero.2 (fun h => (mem_erase.1 hb).1 (hβ h).symm)
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact (mul_eq_zero.1 h').resolve_right (hu a)
    · exact absurd h' hD
  · intro b _ hba
    rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hba, mem_univ a⟩) (sub_self _), mul_zero]
  · intro h; exact absurd (mem_univ a) h


lemma cauchyDet {k : ℕ} (B : Matrix (Fin k) (Fin k) F)
    (β y u r : Fin k → F) (hb : Function.Injective β) (hy : Function.Injective y)
    (hu : ∀ i, u i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (h : ∀ i j, B i j * (y j - β i) = u i * r j) : B.det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv
  apply ip1_indep β hb u hu v (univ.image y)
  · simp [card_image_of_injective _ hy]
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  apply mul_right_cancel₀ (hr j)
  rw [zero_mul,sum_mul]
  have H := congrFun hv0 j
  change ∑ i, v i * B i j = 0 at H
  rw [← zero_mul (∏ i, (y j - β i)),← H,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i)]
  linear_combination -(v i * ∏ b ∈ univ.erase i, (y j - β b)) * h i j

variable {p : ℕ} [Fact p.Prime]

lemma sqinj {a b : ℤ} (ha : 0<a ∧ 2*a<p) (hb : 0<b ∧ 2*b<p)
    (he : (a:ZMod p)^2 = (b:ZMod p)^2) : a=b := by
  by_contra hn
  obtain ⟨x,y⟩ := units ha hb hn
  apply mul_ne_zero x y
  linear_combination -he

lemma Lunit {m : ℕ} (hp : 3*m < p) (hp7 : 7 ≤ p) (i : Fin (m)) :
    (L m (idx i):ZMod p) ≠ 0 := by
  have hh := idxBounds i
  have hM : M m (idx i) < (p:ℤ) := by unfold M; split <;> omega
  let s := Icc 1 (M m (idx i))
  have hd : s.lcm id ∣ ∏ a ∈ s, a := by
    apply Finset.lcm_dvd
    intro b hb
    exact dvd_prod_of_mem id hb
  have hn : ((s.lcm id:ℤ):ZMod p) ≠ 0 := by
    obtain ⟨z,hz⟩ := hd
    have hu : ((∏ a ∈ s, a : ℤ):ZMod p) ≠ 0 := by
      rw [Int.cast_prod,prod_ne_zero_iff]
      intro a ha
      rw [mem_Icc] at ha
      exact smallNZ _ (by omega) (by omega)
    rw [hz,Int.cast_mul] at hu
    exact left_ne_zero_of_mul hu
  rw [L,Int.cast_mul]
  exact mul_ne_zero (smallNZ _ (by decide) (by omega)) hn

theorem anchor {m : ℕ} (hp : 7 ≤ p) (hpm : 3*m < p)
    (hc : p/4-p/6=m) (hw : IsWief p) : (A m).det ≠ 0 := by
  let I := Fin (m)
  let e : I ≃ ↥(S p) := Fintype.equivOfCardEq (by simp [I,cardS,hc])
  let t (j : Fin (m)) := (e j).val
  let l (i : Fin (m)) := (L m (idx i):ZMod p)
  let β (i : Fin (m)) := (idx i:ZMod p)^2
  let y (j : Fin (m)) := (t j:ZMod p)^2
  have ha (i : Fin (m)) : Good p (idx i) := by
    have := idxBounds i
    unfold Good; rw [inS]; omega
  have ht (j : Fin (m)) : t j ∈ S p := (e j).property
  have hb : Function.Injective β := by
    intro i j h
    have he := sqinj (ha i).1 (ha j).1 h
    unfold idx at he; exact Fin.ext (by omega)
  have hy : Function.Injective y := by
    intro i j h
    exact e.injective (Subtype.ext (sqinj (posS (ht i)) (posS (ht j)) h))
  have hl (i : Fin (m)) : l i ≠ 0 := Lunit hpm hp i
  have h2 : (2:ZMod p) ≠ 0 := by exact_mod_cast fq_natCast_ne_zero p 2 (by decide) (by omega)
  let U : Matrix (Fin (m)) (Fin (m)) (ZMod p) := Matrix.of fun i j => l i * E p (idx i) (t j)
  let V : Matrix (Fin (m)) (Fin (m)) (ZMod p) := Matrix.of fun i j => l i * O p (idx i) (t j) 1
  have pair (i j : Fin (m)) := units (ha i).1 (posS (ht j))
    (show idx i ≠ t j from fun hh => (ha i).2 (hh.symm ▸ ht j))
  have hu : U.det ≠ 0 := by
    apply cauchyDet U β y (fun i => l i * (-2) * idx i) (fun _ => 1) hb hy
    · intro i
      exact mul_ne_zero (mul_ne_zero (hl i) (neg_ne_zero.mpr h2))
        (smallNZ _ (ha i).1.1 (by have := (ha i).1; omega))
    · intro; exact one_ne_zero
    intro i j
    obtain ⟨x,z⟩ := pair i j
    simp only [U,Matrix.of_apply,E,y,β]
    field_simp
    ring
  have hv : V.det ≠ 0 := by
    apply cauchyDet V β y l (fun j => 2 * t j) hb hy hl
    · intro j
      have := posS (ht j)
      exact mul_ne_zero h2 (smallNZ _ this.1 (by omega))
    intro i j
    obtain ⟨x,z⟩ := pair i j
    simp only [V,Matrix.of_apply,O,y,β,pow_one]
    field_simp
    ring
  let f := Int.castRingHom (ZMod p)
  have fac : (A m).map f = U * V.transpose := by
    ext i j
    have rr := ((Red.int (L m (idx i))).mul (Red.int (L m (idx j)))).mul
      (gg hp hw (ha i) (ha j))
    rw [← A_spec] at rr
    change f (A m i j) = _
    rw [show f (A m i j) = _ from (Red.int (A m i j)).unique rr, mul_sum, Matrix.mul_apply]
    rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e]
    apply sum_congr rfl
    intro k _
    simp only [U,V,transpose_apply,Matrix.of_apply,l,t]
    ring
  intro h0
  have hh : f (A m).det = 0 := by rw [h0,map_zero]
  rw [RingHom.map_det,RingHom.mapMatrix_apply,fac,det_mul,det_transpose] at hh
  exact mul_ne_zero hu hv hh

theorem anchor17 {m : ℕ} (hp : 7 ≤ p) (h : p=24*m+1 ∨ p=24*m+7)
    (hw : IsWief p) : (A (2*m)).det ≠ 0 :=
  anchor hp (by omega) (by omega) hw
#print axioms anchor17
end Blocks
