module
public import FullRank
public import Mathlib.LinearAlgebra.Matrix.Transvection
@[expose] public section
noncomputable section
namespace Blocks
open Finset Matrix
variable {p : ℕ} [Fact p.Prime]

-- Integer variant of Bachmann's transvection argument (NonWolstenholme/RankVal.lean).
theorem det_pow {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) :
    (p:ℤ)^(Fintype.card I - (A.map (Int.castRingHom (ZMod p))).rank) ∣ A.det := by
  classical
  let f := Int.castRingHom (ZMod p)
  let L : ZMod p → ℤ := fun x => x.val
  have hL : ∀ x, f (L x) = x := fun x => by simp [L,f]
  obtain ⟨l,l',D,hD⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal (A.map f)
  let Pb := (l.map Matrix.TransvectionStruct.toMatrix).prod
  let Qb := (l'.map Matrix.TransvectionStruct.toMatrix).prod
  let P := Pb.map L
  let Q := Qb.map L
  have hPr : P.map f = Pb := by ext i j; simp [P,hL]
  have hQr : Q.map f = Qb := by ext i j; simp [Q,hL]
  have hdPb : Pb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l
  have hdQb : Qb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l'
  have hdetP : ¬ (p:ℤ) ∣ P.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f P.det ≠ 0
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hPr,hdPb]; exact one_ne_zero
  have hdetQ : ¬ (p:ℤ) ∣ Q.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f Q.det ≠ 0
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hQr,hdQb]; exact one_ne_zero
  let M := P*A*Q
  have hMr : M.map f = Matrix.diagonal D := by
    simp only [M,Matrix.map_mul,hPr,hQr]
    exact hD
  have hr : (A.map f).rank = (univ.filter (fun i => D i ≠ 0)).card := by
    have H : (Matrix.diagonal D).rank = Fintype.card {i // D i ≠ 0} := Matrix.rank_diagonal D
    rw [← hD,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [hdQb]; exact isUnit_one),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [hdPb]; exact isUnit_one),
      Fintype.card_subtype] at H
    exact H
  let Z := univ.filter (fun i => D i = 0)
  have hc : Fintype.card I - (A.map f).rank = Z.card := by
    rw [hr,show univ.filter (fun i => D i ≠ 0) = Zᶜ by ext; simp [Z],card_compl]
    have := card_le_univ Z
    omega
  have hM : (p:ℤ)^Z.card ∣ M.det := by
    rw [← det_transpose,det_apply']
    apply Finset.dvd_sum
    intro σ _
    apply dvd_mul_of_dvd_right
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset Z univ _ Z.subset_univ)
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [transpose_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change M.map f i (σ i) = 0
    rw [hMr,diagonal_apply]
    split
    · exact (mem_filter.mp hi).2
    · rfl
  change (p:ℤ) ^ (Fintype.card I - (A.map f).rank) ∣ _
  rw [hc]
  have pp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  rw [show M=P*A*Q from rfl,det_mul,det_mul] at hM
  exact pp.pow_dvd_of_dvd_mul_left _ hdetP (pp.pow_dvd_of_dvd_mul_right _ hdetQ hM)

#print axioms det_pow
end Blocks
