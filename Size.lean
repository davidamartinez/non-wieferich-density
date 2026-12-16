module
public import Anchor
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Ramps
@[expose] public section
noncomputable section
namespace Blocks
open Finset Real Filter Topology Chebyshev
open Nat (lcmUpto lcmUpto_pos)

lemma boundTerm (d i : ℤ) (hd : d=2 ∨ d=3) {k : ℕ} (hk : k=1 ∨ k=2) :
    |term ℚ d i ^ k| ≤ 9 := by
  have hn : 1 ≤ |d*i-1| := by
    rcases le_total 0 (d*i-1) with h|h
    · rw [abs_of_nonneg h]; rcases hd with rfl|rfl <;> omega
    · rw [abs_of_nonpos h]; rcases hd with rfl|rfl <;> omega
  have hz : (1:ℚ) ≤ ((|d*i-1|:ℤ):ℚ) := by exact_mod_cast hn
  have h : |term ℚ d i| ≤ 3 := by
    rw [term,abs_div,abs_of_pos (by linarith : 0 < ((|d*i-1|:ℤ):ℚ)),div_le_iff₀ (by linarith)]
    have : |(d:ℚ)| ≤ 3 := by rcases hd with rfl|rfl <;> norm_num
    linarith
  rw [abs_pow]
  rcases hk with rfl|rfl
  · rw [pow_one]; linarith
  · nlinarith [abs_nonneg (term ℚ d i)]

lemma boundD {n : ℕ} {a : ℤ} (ha : 1≤a ∧ a≤(n:ℤ)) {k : ℕ} (hk : k=1 ∨ k=2) :
    |D ℚ a k| ≤ 36*n := by
  have hc : (J a (-a) a).card ≤ 2*n := by
    refine (card_filter_le _ _).trans ?_
    rw [Int.card_Ioc]; omega
  have aux (d : ℤ) (hd : d=2 ∨ d=3) : |strip ℚ a d k| ≤ 18*n := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun i (_ : i ∈ J a (-a) a) => boundTerm d i hd hk)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have : ((J a (-a) a).card:ℚ) ≤ 2*n := by exact_mod_cast hc
    linarith
  unfold D
  apply (abs_sub _ _).trans
  linarith [aux 2 (.inl rfl),aux 3 (.inr rfl)]

lemma boundK {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) : |K ℚ (idx i) (idx j)| ≤ 144 * (n:ℚ)^2 := by
  have ha := idxBounds i
  have hb := idxBounds j
  have hn' : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  unfold K
  split
  · apply (boundD ha (Or.inr rfl)).trans; nlinarith
  next h =>
    let z := (idx j + idx i)*(idx j - idx i)
    have hz : z ≠ 0 := mul_ne_zero (by omega) (by omega)
    have h1 : 1 ≤ |z| := by
      rcases le_total 0 z with hh|hh
      · rw [abs_of_nonneg hh]; omega
      · rw [abs_of_nonpos hh]; omega
    have hu : (1:ℚ) ≤ |(z:ℚ)| := by exact_mod_cast h1
    have hc : |coeff ℚ (idx i) (idx j)| ≤ 2*n := by
      unfold coeff
      rw [← Int.cast_add,← Int.cast_sub,← Int.cast_mul,abs_div]
      change |2*(idx i:ℚ)| / |(z:ℚ)| ≤ _
      rw [div_le_iff₀ (by linarith : 0 < |(z:ℚ)|)]
      have hx : (idx i:ℚ) ≤ n := by exact_mod_cast ha.2
      have hy : 1 ≤ (idx i:ℚ) := by exact_mod_cast ha.1
      rw [abs_of_pos (by linarith : 0 < 2*(idx i:ℚ))]
      nlinarith
    rw [abs_mul]
    have hd := (abs_sub (D ℚ (idx i) 1) (D ℚ (idx j) 1)).trans
      (add_le_add (boundD ha (.inl rfl)) (boundD hb (.inl rfl)))
    apply (mul_le_mul hc hd (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)

def Dmat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => K ℚ (idx i) (idx j)
lemma det_eq (n : ℕ) : ((A n).det:ℚ) =
    (∏ i : Fin n, (L n (idx i):ℚ))^2 * (Dmat n).det := by
  let v (i : Fin n) : ℚ := L n (idx i)
  let f := Int.castRingHom ℚ
  have he : (A n).map f = Matrix.of (fun i j => v i *
      (Matrix.of fun a b => v b * Dmat n a b) i j) := by
    ext i j
    simp [f,v,A_spec,Dmat,mul_assoc]
  change f (A n).det = _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he,Matrix.det_mul_column,Matrix.det_mul_row,sq,mul_assoc]

lemma det_small1 {n : ℕ} (hn : 1 ≤ n) : |(Dmat n).det| ≤ (144*(n:ℚ)^3)^n := by
  have hh := Matrix.det_le (A:=Dmat n) (abv:=AbsoluteValue.abs) (x:=144*(n:ℚ)^2)
    (fun i j => boundK hn i j)
  rw [Fintype.card_fin,nsmul_eq_mul] at hh
  have h : (n.factorial:ℚ) ≤ (n:ℚ)^n := by exact_mod_cast n.factorial_le_pow
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (144*(n:ℚ)^2)^n)).trans
  rw [← mul_pow,show (n:ℚ)*(144*n^2)=144*n^3 by ring]

def potential (n k : ℕ) : ℤ := max 0 (2*((k:ℤ)-k%2+2)-n)
lemma msum (n : ℕ) : 8*(∑ i : Fin n, M n (idx i)) ≤ 13*(n:ℤ)^2 + 12*n + 16 := by
  let f (i : ℕ) := M n ((i:ℤ)+1)
  have aux (k : ℕ) :
      8*(∑ i ∈ range k, f i) ≤ 8*k*(n:ℤ) + 4*(k:ℤ)*((k:ℤ)+1) + (potential n k)^2 := by
    induction k with
    | zero => simp [sq_nonneg]
    | succ k ih =>
      rw [sum_range_succ]
      push_cast
      have step : 8*f k ≤ 8*((n:ℤ)+k+1)+(potential n (k+1))^2-(potential n k)^2 := by
        have h0 : 0 ≤ potential n k := by unfold potential; omega
        have h1 : potential n k ≤ potential n (k+1) := by unfold potential; omega
        by_cases hh : f k ≤ (n:ℤ)+k+1
        · nlinarith
        · have e : f k = 3*((k:ℤ)+1) := by unfold f M at *; split at hh <;> split <;> omega
          have e1 : potential n k = 2*((k:ℤ)+1)-n := by
            unfold potential; unfold f M at hh; split at hh <;> omega
          have e2 : potential n (k+1) = 2*((k:ℤ)+1)+4-n := by
            unfold potential; unfold f M at hh; split at hh <;> omega
          rw [e,e1,e2]; nlinarith
      linarith
  change 8*(∑ i : Fin n, f i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  have hb : 0 ≤ potential n n ∧ potential n n ≤ (n:ℤ)+4 := by unfold potential; omega
  nlinarith [aux n]

lemma Lbound (n : ℕ) (a : ℤ) :
    |(L n a:ℝ)| ≤ 2*(lcmUpto (M n a).toNat:ℝ) := by
  let c := lcmUpto (M n a).toNat
  have hc : 0 < c := lcmUpto_pos _
  have hd : L n a ∣ (2:ℤ)*c := by
    apply mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro b hb
    rw [mem_Icc] at hb
    have H : b.toNat ∣ c := by
      unfold c Nat.lcmUpto; exact Finset.dvd_lcm (f:=id) (b:=b.toNat) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have H' : (b.toNat:ℤ) ∣ (c:ℤ) := by exact_mod_cast H
    rw [Int.toNat_of_nonneg (by omega)] at H'
    exact H'
  have H := Int.le_of_dvd (by positivity : 0 < (2:ℤ)*c) ((abs_dvd _ _).mpr hd)
  exact_mod_cast H

lemma Lpos (n : ℕ) (i : Fin n) : (L n (idx i):ℝ) ≠ 0 := by
  have H : L n (idx i) ≠ 0 := by simp [L]
  exact_mod_cast H

lemma logD (n : ℕ) (hn : 1 ≤ n) (hnz : (A n).det ≠ 0) :
    log ((A n).det:ℝ) ≤
    2*(∑ i : Fin n, log (L n (idx i):ℝ)) + n*(log 144 + 3*log n) := by
  have h : ((A n).det:ℝ) =
      (∏ i : Fin n, (L n (idx i):ℝ))^2 * ((Dmat n).det:ℝ) := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) (det_eq n)
  have nn : ((A n).det:ℝ) ≠ 0 := by exact_mod_cast hnz
  rw [h] at nn
  have h1 := left_ne_zero_of_mul nn
  have h2 := right_ne_zero_of_mul nn
  have h3 : |((Dmat n).det:ℝ)| ≤ (144*(n:ℝ)^3)^n := by exact_mod_cast det_small1 hn
  rw [h, Real.log_mul h1 h2, log_pow, log_prod (fun i _ => Lpos n i)]
  push_cast
  apply add_le_add le_rfl
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hh := log_le_log (abs_pos.mpr h2) h3
  rw [log_abs,log_pow,log_mul (by norm_num) (by positivity),log_pow] at hh
  push_cast at hh
  exact hh

lemma asympDet (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (A n).det ≠ 0 → log ((A n).det:ℝ) ≤ (13/4+ε)*(n:ℝ)^2 := by
  let d := ε/10
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Nat.tendsto_log_lcmUpto_div_atTop.eventually (gt_mem_nhds (show (1:ℝ)<1+d by linarith)))
  have ht : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hk : Tendsto (fun n : ℕ =>
      ((2*log 2+7*(1+d)+log 144)/(n:ℝ)) + 3*(log n/n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2*log 2+7*(1+d)+log 144)).add (ht.const_mul 3)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
    hk.eventually (gt_mem_nhds hd)] with n hn hn1 herr
  intro hnz
  apply (logD n hn1 hnz).trans
  have H (i : Fin n) : log (L n (idx i):ℝ) ≤ log 2 + (1+d)*(M n (idx i):ℝ) := by
    have H1 := idxBounds i
    have H2 : (n:ℤ) ≤ M n (idx i) := by unfold M; split <;> omega
    let j := (M n (idx i)).toNat
    have hj : n ≤ j := by unfold j; omega
    have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0<j by omega)
    have hL : (0:ℝ)<lcmUpto j := by exact_mod_cast lcmUpto_pos j
    have h := (div_lt_iff₀ hj').mp (hN j (by omega))
    have hjm : (j:ℝ) = (M n (idx i):ℝ) := by
      rw [← Int.cast_natCast,show (j:ℤ)=M n (idx i) by unfold j; omega]
    rw [hjm] at h
    have hb := Real.log_le_log (abs_pos.mpr (Lpos n i)) (Lbound n (idx i))
    rw [Real.log_abs,Real.log_mul (by norm_num) hL.ne'] at hb
    exact hb.trans (add_le_add le_rfl h.le)
  have ss := sum_le_sum (s:=univ) (fun i _ => H i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at ss
  have ms : 8*(∑ i : Fin n, (M n (idx i):ℝ)) ≤ 13*(n:ℝ)^2 + 12*n + 16 := by
    exact_mod_cast msum n
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hms : 2*(∑ i : Fin n, (M n (idx i):ℝ)) ≤ 13/4*(n:ℝ)^2+7*n := by linarith
  have Hbig := mul_le_mul_of_nonneg_left hms (show 0 ≤ 1+d by linarith)
  change _ / (n:ℝ) + 3*(log n/n) < d at herr
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (by linarith : 0<(n:ℝ))] at herr
  have hsmall := mul_le_mul_of_nonneg_right herr.le (show 0 ≤ (n:ℝ) by positivity)
  have hd2 : ε = 10*d := by unfold d; ring
  rw [hd2]
  linarith [show 0 ≤ d*(n:ℝ)^2 by positivity]
#print axioms asympDet
end Blocks
