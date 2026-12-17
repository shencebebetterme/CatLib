/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:57:07 +08:00
-/
import CatLib.TensorCategory.Crossed.TannakianEmbedding
import CatLib.TensorCategory.Crossed.RecoverGauging

/-! The converse construction of EGNO Theorem 8.24.3. -/

open CategoryTheory CatLib
open CatLib.GaloisAlgebra

example {C G : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [RigidCategory C] [BraidedCategory C] [Group G] [Finite G]
    (A : Mon C) [IsCommMonObj A.X] (ρ : G →* End A) [IsIso (canonicalMap A ρ)]
    (sep : IsSeparableAlgebraObject A.X) (M : RightModules A.X) [Simple M] :
    ∃! g : G, IsTwistedLocal A ρ g M :=
  existsUnique_twistedLocal A ρ sep M

#check Deequivariantization.exists_crossed_recovery
#print axioms GaloisAlgebra.moduleGaloisIso
#print axioms GaloisAlgebra.monodromyAction
#print axioms GaloisAlgebra.chargeEnd_intertwines
#print axioms GaloisAlgebra.existsUnique_twistedLocal
#print axioms GaloisAlgebra.comparison_braided_of_quotient
#print axioms Deequivariantization.exists_crossed_recovery
#print axioms Deequivariantization.exists_gaugedRepIso
#print axioms CrossedBraiding.PreservesGauging.component
#print axioms CrossedBraiding.PreservesGauging.cross
#print axioms EquivariantObject.recoveryOver_braiding
#print axioms CrossedBraiding.exists_crossed_equivalence
