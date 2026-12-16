module
public import Review.Claim
public import Discount
public section

theorem formal_density_matches : Reader.explicitBound :=
  base_two_nonWieferich_refined

theorem formal_sixteen_matches : Reader.strictBound :=
  base_two_nonWieferich_sixteen

#print axioms formal_density_matches
#print axioms formal_sixteen_matches
