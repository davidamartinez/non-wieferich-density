module
public import FullRank
public import Mathlib.Algebra.GCDMonoid.Finset
@[expose] public section
noncomputable section
namespace Blocks
open Finset
def M (m : ℕ) (a : ℤ) := if a%2=0 then max ((m:ℤ)+a) (3*a) else (m:ℤ)+a
def L (m : ℕ) (a : ℤ) : ℤ := 2 * (Icc 1 (M m a)).lcm id
def Whole (q : ℚ) : Prop := ∃ z : ℤ, q=z
namespace Whole
lemma mul {q r : ℚ} (h : Whole q) (g : Whole r) : Whole (q*r) := by
  obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := g; exact ⟨i*j,by simp⟩
lemma sub {q r : ℚ} (h : Whole q) (g : Whole r) : Whole (q-r) := by
  obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := g; exact ⟨i-j,by simp⟩
lemma pow {q : ℚ} (h : Whole q) (k : ℕ) : Whole (q^k) := by
  obtain ⟨i,rfl⟩ := h; exact ⟨i^k,by simp⟩
lemma sum (s : Finset ℤ) (f : ℤ → ℚ) (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  choose! z hz using h
  exact ⟨∑ i ∈ s, z i, by push_cast; exact sum_congr rfl hz⟩
lemma div {a d : ℤ} (h : d ∣ a) : Whole ((a:ℚ)/d) := by
  obtain ⟨z,rfl⟩ := h
  by_cases hd : d=0
  · exact ⟨0,by simp [hd]⟩
  have hn : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  exact ⟨z,by push_cast; field_simp⟩
end Whole

lemma dvdL {m : ℕ} {a z : ℤ} (hz : 1 ≤ |z|) (hu : |z| ≤ M m a) : z ∣ L m a := by
  rw [← abs_dvd]
  exact dvd_mul_of_dvd_right (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hz,hu⟩)) _

lemma termDvd {m : ℕ} {a d i : ℤ} (ha : 1≤a ∧ a≤(m:ℤ))
    (hd : d=2 ∨ d=3) (hi : i ∈ J a (-a) a) : |d*i-1| ∣ L m a := by
  rw [memJ] at hi
  rw [abs_dvd]
  rcases hd with rfl|rfl
  · apply dvdL
    · rcases le_total 0 (2*i-1) with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    · unfold M; split <;> rw [abs_le] <;> omega
  by_cases he : a%2=0
  · apply dvdL
    · rcases le_total 0 (3*i-1) with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    · simp only [M,he,ite_true]; rw [abs_le]; omega
  let z := (3*i-1)/2
  have heq : 3*i-1 = 2*z := by unfold z; omega
  have hb : 1 ≤ |z| := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hu : |z| ≤ M m a := by simp only [M,he,ite_false]; rw [abs_le]; omega
  rw [heq]
  apply mul_dvd_mul_left
  rw [← abs_dvd]
  exact Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hb,hu⟩)

lemma wholeD {m : ℕ} {a : ℤ} (ha : 1≤a ∧ a≤(m:ℤ)) (k : ℕ) :
    Whole ((L m a:ℚ)^k * D ℚ a k) := by
  have aux (d : ℤ) (hd : d=2 ∨ d=3) : Whole ((L m a:ℚ)^k * strip ℚ a d k) := by
    rw [strip,mul_sum]
    apply Whole.sum
    intro i hi
    rw [← mul_pow,term,mul_div_assoc',mul_comm, mul_div_assoc]
    exact (Whole.mul ⟨d,rfl⟩ (Whole.div (termDvd ha hd hi))).pow k
  rw [D,mul_sub]
  exact (aux 2 (.inl rfl)).sub (aux 3 (.inr rfl))

lemma wholeCoeff {m : ℕ} {a b : ℤ} (ha : 1≤a ∧ a≤(m:ℤ)) (hb : 1≤b ∧ b≤(m:ℤ))
    (hne : a≠b) {z : ℤ} (hz : z=a ∨ z=b) :
    Whole ((L m z:ℚ)*coeff ℚ a b) := by
  have hm : b-a ∣ L m z := by
    apply dvdL
    · rcases le_total a b with h|h
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_le]; unfold M; split <;> omega
  have hp : b+a ∣ L m z := by
    apply dvdL <;> rw [abs_of_pos (by omega)]
    · omega
    · unfold M; split <;> omega
  have x : (b:ℚ)+a ≠ 0 := by exact_mod_cast (show b+a≠0 by omega)
  have y : (b:ℚ)-a ≠ 0 := by exact_mod_cast (show b-a≠0 by omega)
  have he : (L m z:ℚ)*coeff ℚ a b =
      (L m z:ℚ)/((b-a:ℤ):ℚ) - (L m z:ℚ)/((b+a:ℤ):ℚ) := by
    unfold coeff; push_cast; field_simp; ring
  rw [he]
  exact (Whole.div hm).sub (Whole.div hp)

lemma wholeEntry {m : ℕ} {a b : ℤ} (ha : 1≤a ∧ a≤(m:ℤ)) (hb : 1≤b ∧ b≤(m:ℤ)) :
    Whole ((L m a:ℚ)*L m b*K ℚ a b) := by
  unfold K
  split
  next h => subst b; rw [← sq]; exact wholeD ha 2
  next h =>
    have H := ((wholeCoeff ha hb h (.inr rfl)).mul (wholeD ha 1)).sub
      ((wholeCoeff ha hb h (.inl rfl)).mul (wholeD hb 1))
    convert H using 1
    ring

lemma idxBounds {m : ℕ} (i : Fin (m)) : 1 ≤ idx i ∧ idx i ≤ (m:ℤ) := by
  unfold idx; omega

def A (m : ℕ) : Matrix (Fin (m)) (Fin (m)) ℤ :=
  Matrix.of fun i j => (wholeEntry (idxBounds i) (idxBounds j)).choose

theorem A_spec {m : ℕ} (i j : Fin (m)) :
    ((A m i j):ℚ) = (L m (idx i):ℚ)*L m (idx j)*K ℚ (idx i) (idx j) :=
  (wholeEntry (idxBounds i) (idxBounds j)).choose_spec.symm
#print axioms A_spec
end Blocks
