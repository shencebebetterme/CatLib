/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:38:15 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Map
public import CatLib.TensorCategory.Deequivariantization.RepRecovery
public import CatLib.TensorCategory.Equivariantization.TensorEquivalence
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

/-- Equivalent central embeddings yield equivariantly tensor-equivalent categories of
modules for the canonical function algebras. -/
theorem CentralSquare.equivariantly_equivalent {J : FDRep k G ⥤ Center C} {K : FDRep k G ⥤ Center D}
    {F : C ⥤ D} [J.Braided] [K.Braided] [F.Monoidal] [F.IsEquivalence]
    [F.Additive] [F.Linear k] (s : CentralSquare J K F) :
    letI := moduleTensor J
    letI := moduleTensor K
    letI := Deequivariantization.action (J ⋙ Center.forget C)
    letI := Deequivariantization.action (K ⋙ Center.forget D)
    letI := Deequivariantization.tensorAction J
    letI := Deequivariantization.tensorAction K
    IsEquivariantlyEquivalent k G (Modules (J ⋙ Center.forget C)) (Modules (K ⋙ Center.forget D)) := by
  let := moduleTensor J
  let := moduleTensor K
  let := centralStructure J
  let := centralStructure K
  let := Deequivariantization.action (J ⋙ Center.forget C)
  let := Deequivariantization.action (K ⋙ Center.forget D)
  let := Deequivariantization.tensorAction J
  let := Deequivariantization.tensorAction K
  let H := s.deequivariantizeEquivalence
  exact ⟨H, s.deequivariantizeMonoidal, inferInstanceAs s.deequivariantize.Additive,
    inferInstanceAs (s.deequivariantize.Linear k), s.deequivariantize_lineator_monoidal⟩

namespace EquivariantObject.RepFrame
variable [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {J : FDRep k G ⥤ Center (EquivariantObject G C)} [J.Braided]
    {K : FDRep k G ⥤ Center (EquivariantObject G D)} [K.Braided]

/-- The original tensor category is recovered from the framed copy of
the representation category inside the center. -/
theorem equivariant_tensor_recovery (a : RepFrame J) :
    letI := moduleTensor J
    letI := Deequivariantization.action (J ⋙ Center.forget (EquivariantObject G C))
    letI := Deequivariantization.tensorAction J
    IsEquivariantlyEquivalent k G C (Modules (J ⋙ Center.forget (EquivariantObject G C))) := by
  let := moduleTensor J
  let := Deequivariantization.action (J ⋙ Center.forget (EquivariantObject G C))
  let := Deequivariantization.tensorAction J
  exact ⟨a.equivariantRecovery, a.recoveryMonoidal, Functor.additive_of_preserves_binary_products _,
    a.recovery_linear, a.recovery_lineator_monoidal⟩

/-- A tensor equivalence over the central representations recovers
an equivariant tensor equivalence of the underlying categories. -/
theorem equivariantly_equivalent (a : RepFrame J) (b : RepFrame K)
    {F : EquivariantObject G C ⥤ EquivariantObject G D} [F.Monoidal] [F.IsEquivalence]
    [F.Additive] [F.Linear k] (s : CentralSquare J K F) :
    IsEquivariantlyEquivalent k G C D := by
  let := moduleTensor J
  let := moduleTensor K
  let := Deequivariantization.action (J ⋙ Center.forget (EquivariantObject G C))
  let := Deequivariantization.action (K ⋙ Center.forget (EquivariantObject G D))
  let := Deequivariantization.tensorAction J
  let := Deequivariantization.tensorAction K
  exact a.equivariant_tensor_recovery.trans
    (s.equivariantly_equivalent.trans b.equivariant_tensor_recovery.symm)

end EquivariantObject.RepFrame
end CatLib
