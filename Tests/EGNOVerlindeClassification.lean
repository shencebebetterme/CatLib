/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:45:27 +08:00
-/
module

import CatLib.Models.VerlindeTwo.QuantumQuotient

noncomputable section

open CatLib CategoryTheory MonoidalCategory
open CatLib.VerlindeTwo CatLib.QuantumSL2

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

example : FusionCategory k (Summand.Quotient hq) := Summand.fusion hq
example : (Summand.project hq).Monoidal := inferInstance

-- This comparison is over the original field and uses the actual quantum tensor.
example (X Y : Summand hq) :
    ((Summand.project hq).obj X ⊗ (Summand.project hq).obj Y) ≅
      (Summand.project hq).obj (X ⊗ Y) :=
  Summand.tensorModules hq X Y

example [IsAlgClosed k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    {p : ℕ} (hp : p.Prime) (h : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ))
    (hn : ¬IsPointedTensorCategory (C := C)) :
    p = 2 ∧ ∃ (r : k) (hr : IsPrimitiveRoot r 8) (E : C ≌ Summand.Quotient hr),
      Nonempty E.functor.Monoidal ∧ E.functor.Linear k :=
  (prime_square_quotient hp h).resolve_left hn

#print axioms complement_negligible
#print axioms TraceZero.tensorRight
#print axioms Resolution.through
#print axioms Resolution.tensorRight
#print axioms Resolution.radical_iff
#print axioms pair_resolution
#print axioms Generators.Word.resolve
#print axioms Envelope.resolve
#print axioms Envelope.negligible_iff
#print axioms Summand.qtrace
#print axioms Generators.Summand.id_survives
#print axioms Generators.Summand.scalar_bijective
#print axioms Generators.Summand.generate
#print axioms Summand.generators
#print axioms Generators.Summand.SumBasis.isBilimit
#print axioms SchurGenerators.multiplicities_isEquivalence
#print axioms Summand.comparison
#print axioms Summand.tensorStructure
#print axioms FusionMultiplicity.Rules.vertexIsBilimit
#print axioms Summand.pairCoordinates_inclusion
#print axioms Summand.tensorPair
#print axioms Summand.simpleEquiv
#print axioms Summand.tensorComparison
#print axioms Summand.tensorModules_naturality
#print axioms Summand.tensorModules_weights
#print axioms Summand.map_embed
#print axioms Summand.embed_assoc
#print axioms Summand.associator_entry
#print axioms Summand.associator_on_alcove
#print axioms Summand.projection_associativity
#print axioms Summand.projection_left_unit
#print axioms Summand.projection_right_unit
#print axioms Summand.projectionMonoidal
#print axioms Summand.fusion
#print axioms Summand.rank
#print axioms prime_square_quotient
