/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:47:03 +08:00
-/
import CatLib.FusionCategory.Witt.PointedField

/-! # Prime lines, Ising and the primary decomposition of Witt classes -/

noncomputable section
open CatLib CatLib.Witt CatLib.WZW.Generation
open scoped DirectSum

section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

example (p : Nat.Primes) (x : pointedPrimary k p) :
    (pointedDecomposition k (DirectSum.of _ p x)).val = x.val := by simp

example (p : Nat.Primes) (a : PointedBlock p) :
    (pointedCoordinatesOver k (DirectSum.of PointedBlock p a)).val =
      (pointedBlockEquivOver k p a).val := by simp

example {x : WittGroup k} (h : x ∈ pointedSubgroup k) : 8 • x = 0 :=
  pointed_exponent h

example (a : ZMod 16) (b : ZMod 2) (u : OddPointedCoordinates) :
    pointedComparison k (pointedIsingCoordinatesOver k ((a,b),u)).val =
      a.val • classOf Ising.model + b.val • semionDifference + (pointedOddCoordinates u).val := by
  simp

end

example : 2 • (primeLine ⟨2,Nat.prime_two⟩).val = 4 • classOf Ising.model := semion_double

example : addOrderOf (primeLine ⟨3,Nat.prime_three⟩).val = 4 :=
  primeLine_order_three _ rfl

example : addOrderOf (primeLine ⟨5,by decide⟩).val = 2 :=
  primeLine_order_one _ rfl

example (a : ZMod 8) (b : ZMod 2) :
    a.val • (2 • classOf Ising.model) + b.val • semionDifference = 0 ↔
      a = 0 ∧ b = 0 := by
  rw [← pointedTwoEquiv_val]
  change (pointedTwoEquiv (a,b)).val = (0 : pointedPrimary ℂ ⟨2,Nat.prime_two⟩).val ↔ _
  rw [← Subtype.ext_iff, EmbeddingLike.map_eq_zero_iff]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

example {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k}
    (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    (∃! a, (pointedIsingCoordinatesOver k a).val = classOf X) ∧ 16 • classOf X = 0 :=
  ⟨weak_coordinates (X:=X) w,weak_exponent (X:=X) w⟩

#print axioms CatLib.Witt.pointedDecomposition
#print axioms CatLib.Witt.pointedPrimary_disjoint
#print axioms CatLib.Witt.pointedCoordinatesOver_of
#print axioms CatLib.Witt.pointedIsingCoordinatesOver_val
#print axioms CatLib.Witt.pointed_exponent
#print axioms CatLib.Witt.weak_coordinates
#print axioms CatLib.Witt.weak_exponent
#print axioms CatLib.Witt.semionDifference_not_ising
