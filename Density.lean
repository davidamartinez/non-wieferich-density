module
public import Combine
@[expose] public section
noncomputable section
namespace Blocks
open Real Finset Filter Topology Chebyshev SquareAudit Asymptotics
open Nat (primesLE primeCounting)
open scoped Classical

lemma dimTop : Tendsto dim atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (12*b+12)] with q hq
  unfold dim
  omega

lemma dimLim : Tendsto (fun q : ℕ => (dim q:ℝ)/q) atTop (𝓝 (1/12)) := by
  have H := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have U := H.const_add (1/12:ℝ)
  have L := H.const_sub (1/12:ℝ)
  rw [add_zero] at U
  rw [sub_zero] at L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L U ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have H : (q:ℝ) ≤ 12*(dim q:ℝ)+12 := by exact_mod_cast (show q ≤ 12*dim q+12 by unfold dim; omega)
    have hq' : 0<(q:ℝ) := by positivity
    field_simp; linarith
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have H : 12*(dim q:ℝ) ≤ (q:ℝ)+12 := by exact_mod_cast (show 12*dim q ≤ q+12 by unfold dim; omega)
    have hq' : 0<(q:ℝ) := by positivity
    field_simp; linarith

lemma piLim : Tendsto (fun q : ℕ => (primeCounting q:ℝ)*log q/q) atTop (𝓝 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (log_pos hx).ne')] at h
  simpa [Function.comp_def,Pi.div_apply,div_div_eq_mul_div] using
    h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

lemma thetaLim : Tendsto (fun q : ℕ => θ q / (q:ℝ)^2) atTop (𝓝 0) := by
  have ht := (tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mul
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [mul_zero] at ht
  apply ht.congr
  intro q
  simp [div_eq_mul_inv,sq,mul_assoc]

lemma atWieferich (d : ℝ) (hd : d < c) : ∀ᶠ q : ℕ in atTop,
    q.Prime → IsWief q → d * primeCounting q ≤ N q := by
  let ε := r*(c-d)
  have he : 0 < ε := mul_pos rr.1 (sub_pos.mpr hd)
  have hlim := (((dimLim.pow 2).const_mul (12*(13/4+ε))).add
    (thetaLim.const_mul 36)).add (piLim.const_mul (d*r))
  have gap : 12*(13/4+ε)*(1/12:ℝ)^2+36*0+d*r*1 < r*c+13/48 := by
    unfold ε at *; linarith
  filter_upwards [hlim.eventually_lt totalLim gap, eventually_ge_atTop 70,
    dimTop.eventually (asympDet ε he)] with q hh hq hdet
  intro hp hw
  change 12*(13/4+ε)*((dim q:ℝ)/q)^2+36*(θ q/(q:ℝ)^2)+
    d*r*((primeCounting q:ℝ)*log q/q) < total q/(q:ℝ)^2 at hh
  have hrq : 0 < (q:ℝ) := by positivity
  field_simp at hh
  have : Fact q.Prime := ⟨hp⟩
  have hb := hdet (anchor (m:=dim q) (by omega : 7≤q) (by unfold dim; omega) rfl hw)
  have hc := combined q hq hp hw
  by_contra! h
  have hlog := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast (show 1≤q by omega))
  have hmul := mul_le_mul_of_nonneg_right h.le (mul_nonneg (mul_nonneg rr.1.le hrq.le) hlog)
  linarith

lemma csmall : c ≤ 1 := by unfold c; linarith [hr.1]

lemma allCutoffs (d : ℝ) (hd : d < c) : ∀ᶠ q : ℕ in atTop,
    d ≤ (N q:ℝ) / primeCounting q := by
  obtain ⟨b,hb,hc⟩ := exists_between hd
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((atWieferich b hc).and (eventually_ge_atTop 7))
  have hs : ∀ q ≥ m, b * primeCounting q ≤ (N q:ℝ) + primeCounting m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      have : b ≤ 1 := hc.le.trans csmall
      linarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α:=ℝ) (primeCounting m)),
        Nat.cast_nonneg (α:=ℝ) (N m)]
    | succ q hq ih =>
      have hn : q+1 ∉ primesLE q := by simp [Nat.mem_primesLE]
      by_cases hp : (q+1).Prime
      · by_cases hw : IsWief (q+1)
        · exact ((hm (q+1) (by omega)).1 hp hw).trans (le_add_of_nonneg_right (by positivity))
        have hx := (hm q hq).2
        have hgood : qualifies (q+1) := ⟨by omega,hw⟩
        have nstep : N (q+1)=N q + 1 := by
          unfold N
          rw [Nat.primesLE_succ,ite_eq_left hp,filter_insert,ite_eq_left hgood,
            card_insert_of_notMem (by simp [hn])]
        have pstep : primeCounting (q+1)=primeCounting q + 1 := by
          rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ,ite_eq_left hp,
            card_insert_of_notMem hn, Nat.primesLE_card_eq_primeCounting]
        rw [nstep,pstep]; push_cast; linarith [csmall]
      · rw [← Nat.primesLE_card_eq_primeCounting,N,Nat.primesLE_succ,ite_eq_right hp,
          Nat.primesLE_card_eq_primeCounting]
        exact ih
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  filter_upwards [eventually_ge_atTop m, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop ((primeCounting m:ℝ)/(b-d)))] with q hq hp h
  change 0 < (primeCounting q:ℝ) at hp
  have hx := (div_le_iff₀ (sub_pos.mpr hb)).mp h
  rw [le_div_iff₀ hp]
  change (primeCounting m:ℝ) ≤ (primeCounting q:ℝ) * (b-d) at hx
  linarith [hs q hq]

lemma exactC : c = 10/11 - Real.sqrt (13/22) := by
  have hp := hr.1
  have hs' := hs
  have hx : 0 ≤ (6/11:ℝ)*h := by linarith
  rw [c,show (13/22:ℝ) = ((6/11)*h)^2 by nlinarith,Real.sqrt_sq hx]

theorem density :
    (10/11 : ℝ) - Real.sqrt (13/22) ≤
    liminf (fun x : ℕ => (N x : ℝ) / primeCounting x) atTop := by
  rw [← exactC]
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun x : ℕ => (N x : ℝ)/primeCounting x) := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with x hx
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (show N x ≤ primeCounting x by
      rw [← Nat.primesLE_card_eq_primeCounting]; exact card_filter_le _ _)
  exact le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le hu.isCoboundedUnder_ge (allCutoffs d hd)

theorem nonWieferich_lower_density :
    (10/11 : ℝ) - Real.sqrt (13/22) ≤
    liminf (fun x : ℕ =>
      (((Icc 0 x).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ ¬ p^2 ∣ 2^(p-1)-1)).card : ℝ)
        / Nat.primeCounting x) atTop := by
  have H (x : ℕ) : N x =
      ((Icc 0 x).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ ¬ p^2 ∣ 2^(p-1)-1)).card := by
    unfold N
    congr 1
    ext p
    simp [Nat.primesLE_eq_filter_Icc_zero,qualifies,IsWief,and_assoc]
  simp_rw [← H]
  exact density

#print axioms nonWieferich_lower_density
end Blocks
