/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:44:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.SourceMonoidal
public import CatLib.Models.VerlindeTwo.ProjectionAssociativity
public import CatLib.Models.VerlindeTwo.ProjectionUnit
public import CatLib.FusionCategory.Equivalence

/-! # The level-two fusion category as a quantum trace quotient

The source has the usual quantum tensor product, acting by the
coproduct on the tensor basis. The projection is strong monoidal
with comparison isomorphisms given by the Clebsch–Gordan channels.
This verifies the tensor structure of the quotient independently
of its description by three multiplicity spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory MonoidalCategory

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

/-- Coherence of the projection for the ordinary module tensor product. -/
def projectionCore : (project hq).CoreMonoidal where
  εIso := vacuumIso hq
  μIso := tensorModules hq
  μIso_hom_natural_left f Z := naturality_right hq _ _ Z f
  μIso_hom_natural_right X f := naturality_left hq X _ _ f
  associativity := projection_associativity hq
  left_unitality := projection_left_unit hq
  right_unitality := projection_right_unit hq

instance projectionMonoidal : (project hq).Monoidal := (projectionCore hq).toMonoidal

/-- The trace quotient with its verified tensor product is a fusion category. -/
@[instance_reducible] def fusion : FusionCategory k (Quotient hq) := by
  letI : RigidCategory (Reduced hq) := by
    unfold Reduced
    rw [quantumRecoupling_eq]
    exact TambaraYamagami.rigidCategory _ _
  exact FusionCategory.ofMonoidalEquivalence k (comparison hq)

/-- The three simple classes are represented by the images of the
vacuum, the two-dimensional Weyl module and the three-dimensional one. -/
theorem rank : Nat.card (SimpleClass (Quotient hq)) = 3 := by
  rw [← Nat.card_congr (simpleEquiv hq), Nat.card_eq_fintype_card]
  decide

end CatLib.VerlindeTwo.Summand
