module
public import Check
@[expose] public section
noncomputable section
namespace Blocks
open Real Finset Filter Topology Chebyshev SquareAudit
open Nat (primesLE primeCounting)
open scoped Classical

-- The cost forgone on the increasing part of the old weight.
def rebate (q p : ℕ) : ℝ := 11 * (ramp ((1+r)/11) q p - ramp (1/11) q p)
def saved (q : ℕ) := ∑ p ∈ primesLE q, rebate q p * log p
def frac : ℝ := (2+r)/22
def improved : ℝ := c / (1 - frac)

lemma rebateLim : Tendsto (fun q : ℕ => saved q / (q:ℝ)^2) atTop (𝓝 (r*frac)) := by
  have ht := ((rampLim (a:=(1+r)/11) (by linarith [rr.1]) (by linarith [rr.2])).sub
    (rampLim (a:=1/11) (by norm_num) (by norm_num))).const_mul 11
  rw [show 11*(((1+r)/11)^2/2-(1/11:ℝ)^2/2) = r*frac by unfold frac; ring] at ht
  apply ht.congr
  intro q
  simp only [saved, rebate, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib]
  ring

lemma rebateBounds (q p : ℕ) :
    0 ≤ rebate q p ∧ rebate q p ≤ r*q ∧ w q p ≤ r*q - rebate q p := by
  have h := mul_nonneg rr.1.le (Nat.cast_nonneg (α:=ℝ) q)
  have k := mul_le_mul_of_nonneg_right rr.2.le (Nat.cast_nonneg (α:=ℝ) q)
  unfold rebate ramp
  refine ⟨?_,?_,?_⟩
  · apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · simp only [max_def]; split_ifs <;> linarith
  · unfold w ramp
    have H : max (1 * (q:ℝ) - p) 0 - max ((1-r)*(q:ℝ)-p) 0 ≤ r*q := by
      simp only [max_def]; split_ifs <;> linarith
    linarith

lemma rebateMono (q : ℕ) : Antitone (rebate q) := by
  intro i j h
  have hh : (i:ℝ) ≤ j := by exact_mod_cast h
  have hr := mul_nonneg rr.1.le (Nat.cast_nonneg (α:=ℝ) q)
  simp only [rebate,ramp,max_def]
  split_ifs <;> linarith

lemma rebateEnd (q : ℕ) : rebate q q = 0 := by
  have k := mul_le_mul_of_nonneg_right rr.2.le (Nat.cast_nonneg (α:=ℝ) q)
  unfold rebate ramp
  rw [max_eq_right (by linarith : (1+r)/11*q-(q:ℝ) ≤ 0),
    max_eq_right (by linarith : 1/11*(q:ℝ)-q ≤ 0)]
  ring

-- Finite Abel summation. The final partial sum need not be bounded.
lemma weightedPrefix (q : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ i < q, ∑ p ∈ primesLE i, f p ≤ B) :
    ∑ p ∈ primesLE q, rebate q p * f p ≤ rebate q 0 * B := by
  have step (i : ℕ) (hi : i ≤ q) :
      (∑ p ∈ primesLE i, rebate q p * f p) +
      rebate q i * (B - ∑ p ∈ primesLE i, f p) ≤ rebate q 0 * B := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := mul_le_mul_of_nonneg_right (rebateMono q (Nat.le_succ i))
        (sub_nonneg.mpr (h i hi))
      have hn : i+1 ∉ primesLE i := by simp [Nat.mem_primesLE]
      specialize ih (by omega)
      rw [Nat.primesLE_succ]
      split
      · rw [sum_insert hn,sum_insert hn]; linarith
      · linarith
  simpa only [rebateEnd,zero_mul,add_zero] using step q le_rfl

def excess (b : ℝ) (q p : ℕ) := b*log p - if qualifies p then log q else 0

lemma pointSaving (b : ℝ) (q p : ℕ) (hq : 70 ≤ q) (hp : p ∈ primesLE q) :
    w q p * log p + b*(rebate q p * log p) ≤
      12*((powerAt q p:ℝ)*log p) + 36*log p +
      (if qualifies p then r*q*log q else 0) + rebate q p * excess b q p := by
  by_cases h : qualifies p
  · have hl := (Nat.prime_of_mem_primesLE hp).two_le
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by omega)
    have hlp := log_nonneg hp1
    have hpp : (p:ℝ) ≤ q := by exact_mod_cast Nat.le_of_mem_primesLE hp
    have H := mul_le_mul (rebateBounds q p).2.2 (log_le_log (by linarith) hpp) hlp
      (sub_nonneg.mpr (rebateBounds q p).2.1)
    have hz : (0:ℝ) ≤ (powerAt q p:ℝ)*log p := by positivity
    simp only [excess,ite_eq_left h]
    linarith
  · have H := individual q p hq hp
    simp only [excess,ite_eq_right h] at H ⊢
    linarith

lemma prefixBound (q : ℕ) (b B : ℝ) (hb : 0 ≤ b)
    (ih : ∀ i < q, b * primeCounting i ≤ (N i : ℝ) + B) :
    ∀ i < q, ∑ p ∈ primesLE i, excess b q p ≤ B * log q := by
  intro i hi
  have hlog := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
  have hs : ∑ p ∈ primesLE i, log p ≤ primeCounting i * log q := by
    have H := sum_le_sum (s:=primesLE i) (g:=fun _ => log q) (f:=fun p : ℕ => log p) (by
      intro p hp
      have hh := Nat.le_of_mem_primesLE hp
      have hpos := (Nat.prime_of_mem_primesLE hp).pos
      exact log_le_log (by positivity) (by exact_mod_cast (show p ≤ q by omega)))
    simpa [sum_const,Nat.primesLE_card_eq_primeCounting] using H
  simp only [excess,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  unfold N at ih
  linarith [mul_le_mul_of_nonneg_left hs hb, mul_le_mul_of_nonneg_right (ih i hi) hlog]

lemma combinedSaving (b B : ℝ) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (q : ℕ) (hq : 70 ≤ q) (hp : q.Prime) (hw : IsWief q)
    (ih : ∀ i < q, b * primeCounting i ≤ (N i : ℝ) + B) :
    total q + b * saved q ≤ 12*log ((A (dim q)).det:ℝ) + 36*θ q +
      ((N q:ℝ) + B)*(r*q*log q) := by
  have : Fact q.Prime := ⟨hp⟩
  have hn := anchor (m:=dim q) (by omega : 7≤q) (by unfold dim; omega) rfl hw
  have H := sum_le_sum (s:=primesLE q) (fun p h => pointSaving b q p hq h)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at H
  have hx := weightedPrefix q (excess b q) _ (prefixBound q b B hb ih)
  have hlog := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
  have hh := hx.trans (mul_le_mul_of_nonneg_right (rebateBounds q 0).2.1 (mul_nonneg hB hlog))
  rw [theta_eq_sum_primesLE_log]
  unfold total saved N
  linarith only [H, hh, logDiv q hn]

lemma fracSmall : 0 < 1-frac := by unfold frac; linarith [rr.2]
lemma improved_small : improved ≤ 1 := by
  rw [improved,div_le_iff₀ fracSmall]
  unfold c frac; linarith [hr.1,rr.2]
lemma improved_pos : 0 < improved := by
  exact div_pos (by unfold c; linarith [hr.2]) fracSmall

lemma transition (d : ℝ) (hd0 : 0 ≤ d) (hd : d < improved) :
    ∀ᶠ q : ℕ in atTop, q.Prime → IsWief q → ∀ B : ℝ, 0 ≤ B →
    (∀ i < q, d * primeCounting i ≤ (N i:ℝ) + B) →
    d * primeCounting q ≤ (N q:ℝ) + B := by
  have hh := (lt_div_iff₀ fracSmall).mp hd
  let ε := r*(c-d*(1-frac))
  have he : 0 < ε := mul_pos rr.1 (sub_pos.mpr hh)
  have hlim := (((dimLim.pow 2).const_mul (12*(13/4+ε))).add
    (thetaLim.const_mul 36)).add (piLim.const_mul (d*r))
  have gap : 12*(13/4+ε)*(1/12:ℝ)^2+36*0+d*r*1 < r*c+13/48+d*(r*frac) := by
    unfold ε at *; linarith
  filter_upwards [hlim.eventually_lt (totalLim.add (rebateLim.const_mul d)) gap,
    eventually_ge_atTop 70, dimTop.eventually (asympDet ε he)] with q H hq hdet
  intro hp hw B hB ih
  change 12*(13/4+ε)*((dim q:ℝ)/q)^2+36*(θ q/(q:ℝ)^2)+
    d*r*((primeCounting q:ℝ)*log q/q) < total q/(q:ℝ)^2 + d*(saved q/(q:ℝ)^2) at H
  have hrq : 0 < (q:ℝ) := by positivity
  field_simp at H
  have : Fact q.Prime := ⟨hp⟩
  have hb := hdet (anchor (m:=dim q) (by omega : 7≤q) (by unfold dim; omega) rfl hw)
  have hc := combinedSaving d B hd0 hB q hq hp hw ih
  by_contra! h
  have hlog := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast (show 1≤q by omega))
  have hmul := mul_le_mul_of_nonneg_right h.le (mul_nonneg (mul_nonneg rr.1.le hrq.le) hlog)
  linarith only [hmul,hc,hb,H]

lemma improvedAll (d : ℝ) (hd : d < improved) : ∀ᶠ q : ℕ in atTop,
    d ≤ (N q:ℝ) / primeCounting q := by
  obtain ⟨b,hb',hc⟩ := exists_between (max_lt hd improved_pos)
  obtain ⟨hb,hpos⟩ := max_lt_iff.mp hb'
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((transition b hpos.le hc).and (eventually_ge_atTop 7))
  have hbone := hc.le.trans improved_small
  have hs : ∀ q : ℕ, b * primeCounting q ≤ (N q:ℝ) + primeCounting m := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      by_cases hsmall : q ≤ m
      · have hm' : (primeCounting q:ℝ) ≤ primeCounting m := by
          exact_mod_cast Nat.monotone_primeCounting hsmall
        linarith [mul_le_mul_of_nonneg_right hbone (Nat.cast_nonneg (α:=ℝ) (primeCounting q)),
          Nat.cast_nonneg (α:=ℝ) (N q)]
      obtain _|q := q
      · omega
      have prev := ih q (by omega)
      have hn : q+1 ∉ primesLE q := by simp [Nat.mem_primesLE]
      by_cases hp : (q+1).Prime
      · by_cases hw : IsWief (q+1)
        · exact (hm (q+1) (by omega)).1 hp hw _ (by positivity) ih
        have hx := (hm (q+1) (by omega)).2
        have hgood : qualifies (q+1) := ⟨by omega,hw⟩
        have nstep : N (q+1)=N q + 1 := by
          unfold N
          rw [Nat.primesLE_succ,ite_eq_left hp,filter_insert,ite_eq_left hgood,
            card_insert_of_notMem (by simp [hn])]
        have pstep : primeCounting (q+1)=primeCounting q + 1 := by
          rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ,ite_eq_left hp,
            card_insert_of_notMem hn, Nat.primesLE_card_eq_primeCounting]
        rw [nstep,pstep]; push_cast; linarith
      · rw [← Nat.primesLE_card_eq_primeCounting,N,Nat.primesLE_succ,ite_eq_right hp,
          Nat.primesLE_card_eq_primeCounting]
        exact prev
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  filter_upwards [eventually_ge_atTop m, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop ((primeCounting m:ℝ)/(b-d)))] with q hq hp h
  change 0 < (primeCounting q:ℝ) at hp
  have hx := (div_le_iff₀ (sub_pos.mpr hb)).mp h
  rw [le_div_iff₀ hp]
  change (primeCounting m:ℝ) ≤ (primeCounting q:ℝ) * (b-d) at hx
  linarith [hs q]

theorem improvedDensity :
    improved ≤
    liminf (fun x : ℕ => (N x : ℝ) / primeCounting x) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun x : ℕ => (N x : ℝ)/primeCounting x) := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with x hx
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (show N x ≤ primeCounting x by
      rw [← Nat.primesLE_card_eq_primeCounting]; exact card_filter_le _ _)
  exact le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le hu.isCoboundedUnder_ge (improvedAll d hd)

lemma exceedsSixteen : (4:ℝ)/25 < improved := by
  rw [improved, lt_div_iff₀ fracSmall]
  have hhi : h < 14093/10000 := by
    by_contra! hbad
    nlinarith [hs]
  unfold c frac r
  linarith

end Blocks
open Filter Finset
open scoped Classical
theorem base_two_nonWieferich_sixteen :
    (4 : ℝ) / 25 <
      Filter.liminf (fun x : ℕ =>
        (((Finset.Icc 0 x).filter (fun p : ℕ =>
          Nat.Prime p ∧ 2 < p ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card : ℝ) /
          (Nat.primeCounting x : ℝ)) Filter.atTop := by
  have H (x : ℕ) : ((Finset.Icc 0 x).filter (fun p : ℕ =>
          Nat.Prime p ∧ 2 < p ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card = Blocks.N x := by
    unfold Blocks.N
    congr 1
    ext p
    have H1 : 1 ≤ 2^(p-1) := Nat.one_le_pow _ _ (by decide)
    have H2 : (2^(p-1) ≡ 1 [MOD p^2]) ↔ p^2 ∣ 2^(p-1)-1 := by
      rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' H1]
    simp [Nat.primesLE_eq_filter_Icc_zero,Blocks.qualifies,Blocks.IsWief,H2,and_assoc]
  simp_rw [H]
  exact lt_of_lt_of_le Blocks.exceedsSixteen Blocks.improvedDensity

#print axioms Blocks.improvedDensity
#print axioms base_two_nonWieferich_sixteen

/-- The sharpened lower bound stated without project-specific definitions. -/
theorem base_two_nonWieferich_refined :
    ((10:ℝ)/11 - Real.sqrt (13/22)) / (1 - (2 + Real.sqrt (143/288))/22) ≤
      Filter.liminf (fun x : ℕ =>
        (((Finset.Icc 0 x).filter (fun p : ℕ =>
          Nat.Prime p ∧ 2 < p ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card : ℝ) /
          (Nat.primeCounting x : ℝ)) Filter.atTop := by
  have H (x : ℕ) : ((Finset.Icc 0 x).filter (fun p : ℕ =>
          Nat.Prime p ∧ 2 < p ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card = Blocks.N x := by
    unfold Blocks.N
    congr 1
    ext p
    have H1 : 1 ≤ 2^(p-1) := Nat.one_le_pow _ _ (by decide)
    have H2 : (2^(p-1) ≡ 1 [MOD p^2]) ↔ p^2 ∣ 2^(p-1)-1 := by
      rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' H1]
    simp [Nat.primesLE_eq_filter_Icc_zero,Blocks.qualifies,Blocks.IsWief,H2,and_assoc]
  simp_rw [H]
  rw [← Blocks.exactC, ← Blocks.rsq, Real.sqrt_sq Blocks.rr.1.le]
  exact Blocks.improvedDensity

#print axioms base_two_nonWieferich_refined
