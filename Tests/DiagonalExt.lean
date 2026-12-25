/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:34:37 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Restricting the double along the diagonal -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example (q : QuasitriangularStructure k H) (hq : q.IsFactorizable) (h : H) :
    DavydovYetter.Hopf.xiEquiv k H q hq (QuantumDouble.ofAlgebra k H h) = Coalgebra.comul (R := k) h :=
  DavydovYetter.Hopf.xi_ofAlgebra k H q h

#print axioms FiniteModuleRep.Diagonal.induce_tmul
#print axioms FiniteModuleRep.Diagonal.adjunction
#print axioms FiniteModuleRep.Diagonal.induction_map
#print axioms FiniteModuleRep.Diagonal.unit_apply
#print axioms FiniteModuleRep.Diagonal.counit_apply
#print axioms FiniteModuleRep.Diagonal.regularIso
#print axioms FiniteModuleRep.Diagonal.augmentation_apply
#print axioms FiniteModuleRep.Diagonal.block_cover_iff
#print axioms FiniteModuleRep.Diagonal.principal_iff
#print axioms FiniteModuleRep.Diagonal.principal_cover
#print axioms FiniteModuleRep.Diagonal.block_dimension
#print axioms FiniteModuleRep.Diagonal.exists_principal
#print axioms FiniteModuleRep.Diagonal.block_multiplicity
#print axioms FiniteModuleRep.Diagonal.principal_unique
#print axioms FiniteModuleRep.Diagonal.other_block
#print axioms QuantumDouble.braidingRetraction
#print axioms QuantumDouble.paired_surjective_iff
#print axioms QuasitriangularStructure.factorizable_iff
#print axioms DavydovYetter.Hopf.xiEquiv
#print axioms DavydovYetter.Hopf.xi_ofAlgebra
#print axioms DavydovYetter.Hopf.xi_formula
#print axioms DavydovYetter.Hopf.xi_counit
#print axioms DavydovYetter.Hopf.xiRestriction
#print axioms DavydovYetter.Hopf.xiForget
#print axioms DavydovYetter.Hopf.xiUnit
#print axioms DavydovYetter.Hopf.xiInduction
#print axioms DavydovYetter.Hopf.xiComplexIso
#print axioms DavydovYetter.Hopf.xiExtEquiv
#print axioms QuasitriangularStructure.pairTwist_isTwist
#print axioms QuasitriangularStructure.pair_intertwine
#print axioms QuasitriangularStructure.pair_comul
#print axioms FiniteModuleRep.Diagonal.twistedDiagonal
#print axioms FiniteModuleRep.Diagonal.monoidal
#print axioms FiniteModuleRep.Diagonal.inverseTensorator_tmul
