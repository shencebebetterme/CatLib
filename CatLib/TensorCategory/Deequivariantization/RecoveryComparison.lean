/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:38:15 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Map
public import CatLib.TensorCategory.Deequivariantization.RepRecovery
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-!
# Recognizing the underlying categories of two equivariantizations

Matching their central representation functors suffices to recover a
tensor equivalence of the categories before equivariantization. The
comparison uses the actual function algebra in each center and has no
restriction on the characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction Deequivariantization
open TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C] [MonoidalLinear k C]
    [Abelian D] [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [MonoidalLinear k D]

/-- Equivalent central embeddings yield tensor-equivalent categories of
modules for the canonical function algebras. -/
theorem CentralSquare.tensor_equivalent {J : FDRep k G ⥤ Center C} {K : FDRep k G ⥤ Center D}
    {F : C ⥤ D} [J.Braided] [K.Braided] [F.Monoidal] [F.IsEquivalence]
    [F.Additive] [F.Linear k] (s : CentralSquare J K F) :
    letI := moduleTensor J
    letI := moduleTensor K
    IsTensorEquivalent k (Modules (J ⋙ Center.forget C)) (Modules (K ⋙ Center.forget D)) := by
  let := moduleTensor J
  let := moduleTensor K
  let := centralStructure J
  let := centralStructure K
  exact ⟨s.deequivariantize, s.deequivariantizeMonoidal,
    IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

namespace EquivariantObject.RepFrame
variable [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {J : FDRep k G ⥤ Center (EquivariantObject G C)} [J.Braided]
    {K : FDRep k G ⥤ Center (EquivariantObject G D)} [K.Braided]

/-- The original tensor category is recovered from the framed copy of
the representation category inside the center. -/
theorem tensor_recovery (a : RepFrame J) :
    letI := moduleTensor J
    IsTensorEquivalent k C (Modules (J ⋙ Center.forget (EquivariantObject G C))) := by
  let := moduleTensor J
  let := Deequivariantization.action (J ⋙ Center.forget (EquivariantObject G C))
  let := a.recovery_linear
  let : a.equivariantRecovery.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨a.equivariantRecovery.toFunctor, a.recoveryMonoidal,
    IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

/-- A tensor equivalence over the central representations recovers
a tensor equivalence of the underlying categories. -/
theorem tensor_equivalent (a : RepFrame J) (b : RepFrame K)
    {F : EquivariantObject G C ⥤ EquivariantObject G D} [F.Monoidal] [F.IsEquivalence]
    [F.Additive] [F.Linear k] (s : CentralSquare J K F) :
    IsTensorEquivalent k C D := by
  let := moduleTensor J
  let := moduleTensor K
  exact a.tensor_recovery.trans (s.tensor_equivalent.trans b.tensor_recovery.symm)

end EquivariantObject.RepFrame
end CatLib
