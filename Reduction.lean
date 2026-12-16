module
public import Entries
@[expose] public section
noncomputable section
namespace Blocks
open Finset
variable {p : ℕ} [Fact p.Prime]

-- A witness to p-integrality together with a specified residue.
def Red (q : ℚ) (x : ZMod p) : Prop :=
  ∃ n d : ℤ, (d : ZMod p) ≠ 0 ∧ q * d = n ∧ x * d = n

namespace Red
variable {q r : ℚ} {x y : ZMod p}
lemma int (n : ℤ) : Red (n : ℚ) (n : ZMod p) :=
  ⟨n,1,by simp,by simp,by simp⟩
lemma zero : Red 0 (0 : ZMod p) := by simpa using int (p:=p) 0
lemma one : Red 1 (1 : ZMod p) := by simpa using int (p:=p) 1
lemma add (h : Red q x) (g : Red r y) : Red (q+r) (x+y) := by
  obtain ⟨n,d,hd,hn,hx⟩ := h
  obtain ⟨m,e,he,hm,hy⟩ := g
  refine ⟨n*e+m*d,d*e, by simpa using mul_ne_zero hd he,?_,?_⟩
  · push_cast; rw [← hn,← hm]; ring
  · push_cast; rw [← hx,← hy]; ring
lemma sub (h : Red q x) (g : Red r y) : Red (q-r) (x-y) := by
  obtain ⟨n,d,hd,hn,hx⟩ := h
  obtain ⟨m,e,he,hm,hy⟩ := g
  refine ⟨n*e-m*d,d*e, by simpa using mul_ne_zero hd he,?_,?_⟩
  · push_cast; rw [← hn,← hm]; ring
  · push_cast; rw [← hx,← hy]; ring
lemma mul (h : Red q x) (g : Red r y) : Red (q*r) (x*y) := by
  obtain ⟨n,d,hd,hn,hx⟩ := h
  obtain ⟨m,e,he,hm,hy⟩ := g
  refine ⟨n*m,d*e, by simpa using mul_ne_zero hd he,?_,?_⟩
  · push_cast; rw [← hn,← hm]; ring
  · push_cast; rw [← hx,← hy]; ring
lemma pow (h : Red q x) (k : ℕ) : Red (q^k) (x^k) := by
  induction k with
  | zero => simpa using one (p:=p)
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma inv (h : Red q x) (hx : x ≠ 0) : Red q⁻¹ x⁻¹ := by
  obtain ⟨n,d,hd,hn,hy⟩ := h
  have hn' : (n : ZMod p) ≠ 0 := hy ▸ mul_ne_zero hx hd
  have hq : q ≠ 0 := by
    intro he
    rw [he,zero_mul] at hn
    have H : n = 0 := by exact_mod_cast hn.symm
    simp [H] at hn'
  exact ⟨d,n,hn',by rw [← hn,inv_mul_cancel_left₀ hq],by rw [← hy,inv_mul_cancel_left₀ hx]⟩
lemma div (h : Red q x) (g : Red r y) (hy : y ≠ 0) : Red (q/r) (x/y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul (g.inv hy)
lemma sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (h : ∀ i ∈ s, Red (f i) (g i)) : Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (p:=p)
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
lemma unique (h : Red q x) (g : Red q y) : x=y := by
  obtain ⟨n,d,hd,hn,hx⟩ := h
  obtain ⟨m,e,he,hm,hy⟩ := g
  have H : n*e=m*d := by
    have : (n:ℚ)*e=(m:ℚ)*d := by rw [← hn,← hm]; ring
    exact_mod_cast this
  have H' : (n:ZMod p)*e=(m:ZMod p)*d := by rw [← Int.cast_mul,← Int.cast_mul,H]
  apply mul_right_cancel₀ (mul_ne_zero hd he)
  rw [← mul_assoc,hx,H',← hy]; ring
end Red
lemma denom (hp : 7 ≤ p) {a d i : ℤ} (ha : 0<a ∧ 2*a<p)
    (hd : d=2 ∨ d=3) (hi : i ∈ J a (-a) a) (hn : |d*i-1| ≠ (p:ℤ)) :
    ((|d*i-1|:ℤ) : ZMod p) ≠ 0 := by
  rw [memJ] at hi
  have H : 0 < |d*i-1| ∧ |d*i-1| < 2*(p:ℤ) := by
    rcases hd with rfl|rfl <;> rw [abs_lt] <;> rw [abs_pos] <;> omega
  by_cases h : |d*i-1| < (p:ℤ)
  · exact smallNZ _ H.1 h
  have hr := smallNZ (p:=p) (|d*i-1|-p) (by omega) (by omega)
  simpa using hr

omit [Fact p.Prime] in
lemma den2 {a i : ℤ} (ha : 0<a ∧ 2*a<p) (hi : i ∈ J a (-a) a) :
    |2*i-1| ≠ (p:ℤ) := by
  rw [memJ] at hi
  exact ne_of_lt (by rw [abs_lt]; omega)

lemma den3 {a i : ℤ} (ha : Good p a) (hi : i ∈ J a (-a) a) :
    |3*i-1| ≠ (p:ℤ) := by
  obtain ⟨ha,hb⟩ := ha
  rw [inS] at hb
  rw [memJ] at hi
  have ho := (Fact.out : p.Prime).eq_two_or_odd
  rcases le_total 0 (3*i-1) with h|h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

lemma regStrip (hp : 7 ≤ p) {a : ℤ} (ha : Good p a) {d : ℤ} (hd : d=2 ∨ d=3) (k : ℕ) :
    Red (strip ℚ a d k) (strip (ZMod p) a d k) := by
  apply Red.sum
  intro i hi
  apply Red.pow
  apply (Red.int d).div (Red.int _)
  apply denom hp ha.1 hd hi
  rcases hd with rfl|rfl
  · exact den2 ha.1 hi
  · exact den3 ha hi

lemma redD (hp : 7 ≤ p) {a : ℤ} (ha : Good p a) (k : ℕ) :
    Red (D ℚ a k) (D (ZMod p) a k) :=
  (regStrip hp ha (.inl rfl) k).sub (regStrip hp ha (.inr rfl) k)

lemma poleIndex (hp : 7 ≤ p) {a : ℤ} (ha : a ∈ S p) :
    ∃ i ∈ J a (-a) a, |3*i-1| = (p:ℤ) ∧ ∀ j : ℤ, |3*j-1| = (p:ℤ) → j=i := by
  rw [inS] at ha
  have pm := (Fact.out : p.Prime)
  have ho := pm.eq_two_or_odd
  have ht : ¬3 ∣ p := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pm).mp h |>.not_lt (by omega)
  have he (j : ℤ) : |3*j-1| = (p:ℤ) ↔ 3*j-1=p ∨ 1-3*j=p := by
    rcases le_total 0 (3*j-1) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  by_cases h : p%6=1
  · refine ⟨-2*((p:ℤ)/6),?_,?_,?_⟩
    · rw [memJ]; omega
    · rw [he]; omega
    · intro j; rw [he]; omega
  · refine ⟨2*((p:ℤ)/6+1),?_,?_,?_⟩
    · rw [memJ]; omega
    · rw [he]; omega
    · intro j; rw [he]; omega

lemma poleD (hp : 7 ≤ p) {a : ℤ} (ha : a ∈ S p) {k : ℕ} (hk : k ≠ 0) :
    Red ((p:ℚ)^k * D ℚ a k) (-(3:ZMod p)^k) := by
  obtain ⟨j,hj,hpole,uniq⟩ := poleIndex hp ha
  have hb := inS.mp ha
  have ha' : 0<a ∧ 2*a<p := by omega
  have rp : Red (p:ℚ) (0:ZMod p) := by simpa using Red.int (p:=p) p
  have aux (d i : ℤ) (hd : d=2 ∨ d=3) (hi : i ∈ J a (-a) a) (hn : |d*i-1| ≠ (p:ℤ)) :
      Red ((p:ℚ)^k * term ℚ d i ^ k) (0:ZMod p) := by
    have H := (rp.pow k).mul (((Red.int d).div (Red.int _) (denom hp ha' hd hi hn)).pow k)
    simpa [term,zero_pow hk] using H
  have r2 : Red ((p:ℚ)^k * strip ℚ a 2 k) (0:ZMod p) := by
    unfold strip
    rw [mul_sum]
    simpa using Red.sum (J a (-a) a) (fun i => (p:ℚ)^k * term ℚ 2 i ^ k)
      (fun _ => (0:ZMod p)) (fun i hi => aux 2 i (.inl rfl) hi (den2 ha' hi))
  have r3 : Red ((p:ℚ)^k * strip ℚ a 3 k) ((3:ZMod p)^k) := by
    unfold strip
    rw [mul_sum]
    have sum3 : (∑ i ∈ J a (-a) a, if i=j then (3:ZMod p)^k else 0) = 3^k := by simp [hj]
    rw [← sum3]
    apply Red.sum
    intro i hi
    split
    next h =>
      subst i
      unfold term
      rw [hpole,← mul_pow]
      have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (show p≠0 by omega)
      push_cast
      rw [mul_div_cancel₀ _ hq]
      simpa using (Red.int (p:=p) 3).pow k
    next h => exact aux 3 i (.inr rfl) hi (fun hh => h (uniq i hh))
  unfold D
  rw [mul_sub]
  simpa using r2.sub r3
end Blocks
