/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:39:47 +08:00
-/
import CatLib.HopfAlgebra.Quantum.SL2.SourceMonoidal
import CatLib.Models.VerlindeTwo.FusionTrees

noncomputable section
open CatLib.VerlindeTwo CatLib.VerlindeTwo.Summand CategoryTheory
open CatLib.QuantumSL2
open scoped MonoidalCategory

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c : Weight) {X Y X' Y' : Summand hq}

example : MonoidalLinear k (Summand hq) := inferInstance
example : (quotientTensor hq).Linear k := inferInstance
example (M : Summand.Quotient hq) : ((quotientTensor hq).obj M).Additive := inferInstance
example (M : Summand.Quotient hq) : ((quotientTensor hq).flip.obj M).Linear k := inferInstance

example (f : X ⟶ X') (g : Y ⟶ Y') :
    ((quotientTensor hq).map ((project hq).map f)).app ((project hq).obj Y) ≫
      ((quotientTensor hq).obj ((project hq).obj X')).map ((project hq).map g) =
        (project hq).map (f ⊗ₘ g) :=
  quotientTensor_map f g

example : (leftTree hq a b c).IsBilimit := leftTreeIsBilimit hq a b c
example : (rightTree hq a b c).IsBilimit := rightTreeIsBilimit hq a b c

#print axioms tensor_relations
#print axioms Generators.Word.relations
#print axioms Generators.Envelope.relations
#print axioms Generators.Summand.representation_gen
#print axioms ECyclic.spherical
#print axioms Negligible.annihilate
#print axioms Negligible.tensorRight
#print axioms Negligible.tensorLeft
#print axioms Generators.Summand.tensorStable
#print axioms Summand.tensorStable
#print axioms quotientTensor
#print axioms quotientTensor_map
#print axioms tensorAssoc_alcove
#print axioms rawAppendInc_eq
#print axioms rawPrependProj_eq
#print axioms tensorLeftUnit_alcove
#print axioms tensorRightUnit_alcove
#print axioms Generators.Summand.sourceMonoidal
#print axioms Generators.Summand.sourcePreadditive
#print axioms Generators.Summand.sourceLinear
#print axioms leftTreeIsBilimit
#print axioms rightTreeIsBilimit
#print axioms left_jointly_epi
#print axioms right_jointly_mono
