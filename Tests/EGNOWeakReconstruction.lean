/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:18:38 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Weak.Antipode
import CatLib.TensorCategory.Reconstruction.Weak.TensorConstraints
import CatLib.TensorCategory.Reconstruction.Weak.TensorImage

/-! EGNO 7.23.11–12. Check that the reconstructed antipode and comparison
work for arbitrary finite modules and that the image and unit constraints
do not introduce extra axioms. -/

open CategoryTheory Limits MonoidalCategory
open CatLib
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

example [RightRigidCategory C] :
    letI := FiberEnd.Weak.coalgebra k F
    IsWeakHopfAlgebra k (End F) (FiberEnd.antipode k F) := by
  let := FiberEnd.Weak.coalgebra k F
  exact ⟨FiberEnd.Weak.isWeakBialgebra k F, FiberEnd.Weak.isWeakAntipode k F⟩

variable [F.Faithful] [PreservesFiniteColimits F]

noncomputable example (M N : FiniteModuleRep k (End F)) :
    letI := FiberEnd.Weak.monoidalCategory k F
    letI := FiberEnd.Weak.coalgebra k F
    M ⊗ N ≅ (FiberEnd.Weak.isWeakBialgebra k F).tensor M N :=
  FiberEnd.Weak.tensorIso k F M N

open CatLib.FiberEnd.Weak

#print axioms CatLib.mapExactPairing
#print axioms CatLib.FiberEnd.antipode
#print axioms CatLib.FiberEnd.hopfAlgebra
#print axioms target_app
#print axioms source_app
#print axioms id_mul_antipode
#print axioms antipode_mul_id
#print axioms antipode_target_evaluation
#print axioms antipode_mul_id_mul_antipode
#print axioms isWeakAntipode
#print axioms equivalence
#print axioms monoidalCategory
#print axioms comparisonMonoidal
#print axioms split_natural
#print axioms split_merge
#print axioms split_left
#print axioms split_right
#print axioms split_associator
#print axioms split_leftUnitor
#print axioms split_rightUnitor
#print axioms CatLib.IsWeakBialgebra.tensor
#print axioms CatLib.IsWeakBialgebra.tensorMap
#print axioms merge_action_split
#print axioms merge_split
#print axioms split_action
#print axioms tensorSpaceEquiv
#print axioms tensorIso
#print axioms tensorIso_natural
