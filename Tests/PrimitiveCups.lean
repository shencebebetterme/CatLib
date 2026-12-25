/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:56:58 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The cup product of primitive elements on the actual tensor powers -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
open ModuleObjects.Diagonal.Bar.Residual
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
  (b c : Coalgebra.skewPrimitive k (1 : H) 1)

example [Coalgebra.IsCocomm k H] : powerAlternate k H (pairClass b c) =
    b.val ⊗ₜ[k] c.val - c.val ⊗ₜ[k] b.val := powerAlternate_pair b c

example (a : groupLikes k H) :
    toFull k H (pairClass b c) =
    toFull k H (pairClass (conjugatePrimitive a b) (conjugatePrimitive a c)) :=
  same_class a b c

#print axioms Cosimplicial.Tangent.AlgebraIso.stabilizer
#print axioms Cosimplicial.Tangent.AlgebraIso.diagonal_map
#print axioms Cosimplicial.Tangent.AlgebraIso.onCycles_map
#print axioms Cosimplicial.Tangent.AlgebraIso.equivariant
#print axioms Cosimplicial.Tangent.AlgebraIso.same_fibre
#print axioms Cosimplicial.Tangent.AlgebraIso.fibre
#print axioms Cosimplicial.Tangent.AlgebraIso.fibre_compare
#print axioms ModuleObjects.Diagonal.Bar.unary_primitive
#print axioms ModuleObjects.Diagonal.Bar.zero_d
#print axioms ModuleObjects.Diagonal.Bar.primitiveCycles
#print axioms ModuleObjects.Diagonal.Bar.primitiveClasses
#print axioms ModuleObjects.Diagonal.Bar.primitiveEquiv
#print axioms ModuleObjects.Diagonal.Bar.primitive_cup
#print axioms ModuleObjects.Diagonal.Bar.primitiveLie
#print axioms ModuleObjects.Diagonal.Bar.primitiveLieEquiv
#print axioms ModuleObjects.Diagonal.Bar.Residual.groupLike_diagonal
#print axioms ModuleObjects.Diagonal.Bar.Residual.onCycles_binary
#print axioms ModuleObjects.Diagonal.Bar.Residual.primitive_conj
#print axioms ModuleObjects.Diagonal.Bar.Residual.conjugatePrimitive
#print axioms ModuleObjects.Diagonal.Bar.Residual.moves_cup
#print axioms ModuleObjects.Diagonal.Bar.Residual.alternating_d
#print axioms ModuleObjects.Diagonal.Bar.Residual.alternate
#print axioms ModuleObjects.Diagonal.Bar.Residual.alternate_cup
#print axioms ModuleObjects.Diagonal.Bar.Residual.toFull
#print axioms ModuleObjects.Diagonal.Bar.Residual.barFibre
#print axioms ModuleObjects.Diagonal.Bar.Residual.barFibre_compare
#print axioms ModuleObjects.Diagonal.Bar.Residual.pairClass
#print axioms ModuleObjects.Diagonal.Bar.Residual.same_class
#print axioms ModuleObjects.Diagonal.Bar.Residual.comparison_zero
#print axioms ModuleObjects.Diagonal.Bar.Residual.powerAlternate_pair
