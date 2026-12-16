module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace SquareAudit
open Matrix
variable {F G B T : Type} [Field F] [Fintype G] [Fintype B] [Fintype T]
  [DecidableEq T] [DecidableEq B]

-- The hypotheses are the four reduced entry identities. The good block
-- is a product indexed by T and each bad index labels a distinct point in T.
theorem square_rank (A : Matrix (G ⊕ B) (G ⊕ B) F)
    (X Y : Matrix G T F) (e : B ↪ T)
    (gg : ∀ a b, A (.inl a) (.inl b) = ∑ t, X a t * Y b t)
    (gb : ∀ a b, A (.inl a) (.inr b) = X a (e b) * (-3))
    (bg : ∀ a b, A (.inr a) (.inl b) = 3 * Y b (e a))
    (bb : ∀ a b, A (.inr a) (.inr b) = if a = b then -9 else 0) :
    A.rank ≤ Fintype.card T := by
  let U : Matrix (G ⊕ B) T F := Matrix.of fun i t =>
    Sum.elim (fun a => X a t) (fun a => if t = e a then 3 else 0) i
  let V : Matrix (G ⊕ B) T F := Matrix.of fun i t =>
    Sum.elim (fun a => Y a t) (fun a => if t = e a then -3 else 0) i
  have fac : A = U * V.transpose := by
    ext i j
    cases i with
    | inl a =>
      cases j with
      | inl b => simpa [U,V,Matrix.mul_apply,Function.swap] using gg a b
      | inr b => simp [gb,U,V,Matrix.mul_apply,Function.swap,mul_ite]
    | inr a =>
      cases j with
      | inl b => simp [bg,U,V,Matrix.mul_apply,Function.swap,ite_mul]
      | inr b =>
        by_cases hab : a = b
        · subst b
          norm_num [bb,U,V,Matrix.mul_apply,Function.swap,ite_mul,mul_ite]
        · have hne : e a ≠ e b := fun h => hab (e.injective h)
          simp [bb,hab,U,V,Matrix.mul_apply,Function.swap,ite_mul,Ne.symm hne]
  rw [fac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

noncomputable def h : ℝ := Real.sqrt (143 / 72)
noncomputable def c : ℝ := 10/11 - (6/11)*h

theorem hs : h^2 = 143/72 := by unfold h; exact Real.sq_sqrt (by norm_num)
theorem hr : 4/3 < h ∧ h < 5/3 := by
  have hn : 0 ≤ h := Real.sqrt_nonneg _
  constructor <;> nlinarith [hs]

theorem bound (d : ℝ)
    (hw : 200/11 - (72/11)*(5/3-h)^2 ≤ 13 + 24*h*d) : c ≤ d := by
  have hp : 0 < h := by linarith [hr.1]
  unfold c
  by_contra! hlt
  nlinarith [hs, mul_lt_mul_of_pos_left hlt hp]

theorem glue (u : ℝ) (hu : u ≤ 1) : c ≤ c*u + (1-u)/4 := by
  have hb : c ≤ 1/4 := by unfold c; linarith [hr.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)]
#print axioms square_rank
#print axioms bound
#print axioms glue
end SquareAudit
