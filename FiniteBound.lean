module
public import Integral
public import DetBound
@[expose] public section
noncomputable section
namespace Blocks
variable {p : ℕ} [Fact p.Prime]

lemma factorL (m : ℕ) (a : ℤ) :
    ∃ z : ℤ, (L m a:ℚ) = (z:ℚ)*scale p a := by
  unfold scale
  split
  next h =>
    obtain ⟨he,hp,_⟩ := inS.mp h
    have hpos := (Fact.out : p.Prime).pos
    have hd : (p:ℤ) ∣ L m a := by
      apply dvdL
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonneg (by omega),M,ite_eq_left he]; omega
    obtain ⟨z,hz⟩ := hd
    exact ⟨z,by rw [hz]; push_cast; ring⟩
  next => exact ⟨L m a,by simp⟩

theorem concreteRank (m : ℕ) (hp : 7 ≤ p) (hw : IsWief p) :
    ((A m).map (Int.castRingHom (ZMod p))).rank ≤ p/4-p/6 + 2*(m - min (m) (p/2)) := by
  choose z hz using factorL (p:=p) m
  apply fullRank hp hw m _ (fun i => (z (idx i):ZMod p))
  intro i j _ _ x hx
  have hh := ((Red.int (z (idx i))).mul hx).mul (Red.int (z (idx j)))
  have eq : ((A m i j):ℚ) = (z (idx i):ℚ) * R p (idx i) (idx j) * z (idx j) := by
    rw [A_spec,hz,hz,R]; ring
  rw [← eq] at hh
  exact (Red.int (A m i j)).unique hh

def loss (m p : ℕ) := m - (p/4-p/6 + 2*(m - min (m) (p/2)))

theorem determinant (m : ℕ) (hp : 7 ≤ p) (hw : IsWief p) :
    (p:ℤ)^(loss m p) ∣ (A m).det := by
  refine dvd_trans (pow_dvd_pow _ ?_) (det_pow (p:=p) (A m))
  rw [Fintype.card_fin]
  exact Nat.sub_le_sub_left (concreteRank m hp hw) _

theorem finite_bound (m : ℕ) (hp : 7 ≤ p) (hw : IsWief p) :
    (p:ℤ)^(loss m p) ∣ (A m).det ∧
    min (11*p-12*m) (12*m-p) ≤ 12*loss m p + 24 :=
  ⟨determinant m hp hw, by unfold loss; omega⟩

#print axioms concreteRank
#print axioms finite_bound
end Blocks
