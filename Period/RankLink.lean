module
public import Period
public import ExactRank
public section
namespace WieferichExcess

/-- A positive corrected contribution is exactly a drop to the smaller rank. -/
theorem rankLink {p n : ℕ} [hp : Fact p.Prime] (h : 7 ≤ p) (hn : 0 < n)
    (hd : p ∣ 2^n-1)
    (A : Matrix ↥(Blocks.halfSet p) ↥(Blocks.halfSet p) (ZMod p))
    (hr : ∀ i j, Blocks.Red (Blocks.R p i.val j.val) (A i j)) :
    0 < contribution n p ↔ A.rank = p/4-p/6 := by
  rw [Blocks.exactRank h A hr]
  have hw := detects hp.out (by omega) hn hd
  unfold contribution
  split <;> omega

#print axioms rankLink
end WieferichExcess
