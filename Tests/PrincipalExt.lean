/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:34:37 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # A self-dual principal cover with one copy of the unit -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open FiniteModuleRep Diagonal
open scoped TensorProduct
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "U" => FiniteModuleRep.restrict k (Bialgebra.comulAlgHom k H)

example (q : QuasitriangularStructure k H) (hq : q.IsFactorizable) :
    ∃ (Q : FiniteModuleRep k (H ⊗[k] H)) (s : Retract Q (regularBimodule k H)),
      IsRelativeCover (U) (s.i ≫ augmentation k H) ∧ Nonempty (Q.dual ≅ Q) ∧
      ∃! S : Subobject Q, Nonempty (FiniteModuleRep.unit k (H ⊗[k] H) ≅ S) := by
  obtain ⟨Q, s, hs, _⟩ := DavydovYetter.Hopf.exists_principal_formula k H q hq
  exact ⟨Q, s, hs, principal_self_dual k H s q hs hq, principal_unit k H s q hs hq⟩

#print axioms FiniteModuleRep.distinguished_ofCharacter
#print axioms FiniteModuleRep.unimodular_iff
#print axioms FiniteModuleRep.centralizes_regular_iff
#print axioms FiniteModuleRep.unimodular_of_factorizable
#print axioms QuasitriangularStructure.integralEquiv_action
#print axioms QuasitriangularStructure.integralEquiv_counit
#print axioms FiniteModuleRep.Diagonal.regularDualIso_counit
#print axioms FiniteModuleRep.Diagonal.principal_integral
#print axioms FiniteModuleRep.Diagonal.principal_dual_projector
#print axioms FiniteModuleRep.Diagonal.principalDualIso_hom
#print axioms FiniteModuleRep.Diagonal.principal_self_dual
#print axioms SelfDualCover.unique_unit
#print axioms SelfDualCover.quotientOfMono
#print axioms FiniteModuleRep.Diagonal.principal_unit_rank
#print axioms FiniteModuleRep.Diagonal.principal_unit
#print axioms FiniteModuleRep.Diagonal.principalQuotient
#print axioms DavydovYetter.Hopf.xiUnitExt
#print axioms DavydovYetter.Hopf.principal_finrank
#print axioms DavydovYetter.Hopf.exists_principal_formula
