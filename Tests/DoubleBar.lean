/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:32:15 +08:00
-/
import papers.P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology.Main

/-! # Comultiplication words and relative projectivity for the double -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open scoped TensorProduct
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example (f : DavydovYetter.Hopf.ReverseDual k H) (h : H) :
    DavydovYetter.Hopf.doubleSpace k H (f ⊗ₜ[k] h) =
      DavydovYetter.Hopf.ofReverse k H f * QuantumDouble.ofAlgebra k H h :=
  DavydovYetter.Hopf.doubleSpace_tmul k H f h

example (X : FiniteModuleRep k (QuantumDouble.reconstructed k H)) :
    (DavydovYetter.Hopf.doubleResolution k H X).Resolves
      (FiniteModuleRep.restrict k (QuantumDouble.ofAlgebra k H)) :=
  DavydovYetter.Hopf.double_resolves k H X

#print axioms DavydovYetter.Hopf.doubleSpace_tmul
#print axioms DavydovYetter.Hopf.doubleCross
#print axioms DavydovYetter.Hopf.doubleEquivalence
#print axioms DavydovYetter.Hopf.double_action
#print axioms DavydovYetter.Hopf.coadjointIso
#print axioms DavydovYetter.Hopf.coadjoint_action
#print axioms DavydovYetter.Hopf.coadjoint_unit
#print axioms DavydovYetter.Hopf.coadjoint_map
#print axioms DavydovYetter.Hopf.coadjoint_counit
#print axioms DavydovYetter.Hopf.coadjoint_mul
#print axioms DavydovYetter.Hopf.coadjoint_family
#print axioms DavydovYetter.Hopf.coadjoint_trivial
#print axioms DavydovYetter.Hopf.moduleAction_apply
#print axioms DavydovYetter.Hopf.actionOfModule_unique
#print axioms DavydovYetter.Hopf.centralModuleIso
#print axioms DavydovYetter.Hopf.iteratedIso
#print axioms DavydovYetter.Hopf.word_ext
#print axioms DavydovYetter.Hopf.word_action
#print axioms DavydovYetter.Hopf.differential_word
#print axioms DavydovYetter.Hopf.doubleDYIso
#print axioms CatLib.Bar.faceSign_mod
#print axioms CatLib.Bar.faceIso_apply
#print axioms DavydovYetter.Hopf.double_resolves
#print axioms DavydovYetter.Hopf.resolutionIso
#print axioms DavydovYetter.Hopf.resolution_left
#print axioms DavydovYetter.Hopf.resolution_word
#print axioms DavydovYetter.Hopf.induction_balanced
#print axioms DavydovYetter.Hopf.induceTensor_action
#print axioms DavydovYetter.Hopf.inductionAdjunction
#print axioms DavydovYetter.Hopf.relativeProjective_iff
#print axioms DavydovYetter.Hopf.projective_dual
