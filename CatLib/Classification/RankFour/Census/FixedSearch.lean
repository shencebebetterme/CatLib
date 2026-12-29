/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:11:51 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.FixedBound
public import CatLib.Classification.RankFour.Census.DNumberObstruction

/-! # The fixed-involution census

The sign character bound reduces the search to three coefficients
below fourteen. Associativity recovers the fourth. The Perron test
discards all but nine triples. The remaining four symmetric pairs
outside the dihedral row violate the d-number criterion.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §6 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.Census

private def checkFixed (a b c : ℕ) : Bool :=
  let d := (b^2+c^2-(2+a*c))/b
  if b=0 ∨ c=0 ∨ d≥14 ∨ 2+a*c+b*d≠b^2+c^2 then true else
  let P := fixedParameters a b c d
  !(perronTest P) || decide (coefficients (gramEntries P) ∈ forbidden) ||
    decide (a=0 ∧ b=1 ∧ c=1 ∧ d=0)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem fixed_table_check :
    (List.range 14).all (fun a => (List.range 14).all (fun b => (List.range 14).all
      (fun c => checkFixed a b c))) = true := by
  decide +kernel

theorem fixed_interior_outputs {a b c d : ℕ} (ha : a<14) (hb : b<14) (hc : c<14)
    (hd : d<14) (bpos : b≠0) (cpos : c≠0) (assoc : 2+a*c+b*d=b^2+c^2)
    (moment : perronTest (fixedParameters a b c d) = true)
    (dn : coefficients (gramEntries (fixedParameters a b c d)) ∉ forbidden) :
    a=0 ∧ b=1 ∧ c=1 ∧ d=0 := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp fixed_table_check _ (List.mem_range.mpr ha))
      _ (List.mem_range.mpr hb)) _ (List.mem_range.mpr hc)
  have recover : (b^2+c^2-(2+a*c))/b=d := by
    rw [←assoc,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero bpos)]
  simpa [checkFixed,recover,bpos,cpos,not_le.mpr hd,assoc,moment,dn] using check

end CatLib.RankFour.Census
