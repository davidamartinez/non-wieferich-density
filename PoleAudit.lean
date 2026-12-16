module
public import Std
public section
namespace PoleAudit
-- For p = 6k ± 1 the unique even index giving a denominator p
-- at the lower endpoint is respectively -2k or 2k.
theorem hit_plus (k a : Int) (hk : k ≥ 1) (ha : a ≥ 1) :
    (∃ i : Int, 2-a ≤ i ∧ i ≤ a ∧ i % 2 = a % 2 ∧
        (3*i-1 = 6*k+1 ∨ 1-3*i = 6*k+1)) ↔
    (a % 2 = 0 ∧ 6*k+1 < 3*a) := by
  constructor
  · rintro ⟨i, hi⟩
    omega
  · intro h
    exact ⟨-2*k, by omega⟩

theorem hit_minus (k a : Int) (hk : k ≥ 1) (ha : a ≥ 1) :
    (∃ i : Int, 2-a ≤ i ∧ i ≤ a ∧ i % 2 = a % 2 ∧
        (3*i-1 = 6*k-1 ∨ 1-3*i = 6*k-1)) ↔
    (a % 2 = 0 ∧ 6*k-1 < 3*a) := by
  constructor
  · rintro ⟨i, hi⟩
    omega
  · intro h
    exact ⟨2*k, by omega⟩

theorem endpoints (p a i : Int) (hp : 2*a < p)
    (hi : 2-a ≤ i) (hi' : i ≤ a) :
    -p < 2*i-1 ∧ 2*i-1 < p ∧ -2*p < 3*i-1 ∧ 3*i-1 < 2*p := by omega

theorem anchors (m r : Nat) (hr : r = 1 ∨ r = 7) :
    (24*m+r)/4 - (24*m+r)/6 = 2*m := by omega

-- Twelve times the deficiency, allowing twenty-four units for floor errors.
theorem weight (m p j : Nat)
    (h : j ≤ p/4-p/6 + 2*(2*m - min (2*m) (p/2))) :
    min (11*p-24*m) (24*m-p) ≤ 12*(2*m-j) + 24 := by omega

#print axioms hit_plus
#print axioms hit_minus
#print axioms endpoints
#print axioms anchors
#print axioms weight
end PoleAudit
