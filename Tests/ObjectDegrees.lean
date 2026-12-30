/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:54:55 +08:00
-/
module

import CatLib.FusionCategory.Grading.EtaleDegrees
import CatLib.FusionCategory.Grading.ComponentTransport
import CatLib.FusionCategory.Grading.HomogeneousImage

/-! # Objectwise support under sums, duality and change of grading -/

open CategoryTheory CatLib MonoidalCategory Limits
open scoped Classical Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k l G H : Type*} [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l] [Group G] [Group H]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [Fintype (SimpleClass C)] [FusionCategory l D] [Fintype (SimpleClass D)]
    (γ : FusionGrading k C G)

-- In a noncommutative group the order of the two factors matters.
example {I : Type*} (X : I → C) [HasBiproduct X] (Y : C) :
    γ.objectDegrees ((⨁ X) ⊗ Yᘁ) = (⋃ i, γ.objectDegrees (X i)) * (γ.objectDegrees Y)⁻¹ := by
  rw [γ.objectDegrees_tensor,γ.objectDegrees_biproduct,γ.objectDegrees_rightDual]

example (X Y : C) [ExactPairing X Y] :
    γ.objectDegrees X = (γ.objectDegrees Y)⁻¹ := by
  rw [γ.objectDegrees_pairing X Y,inv_inv]

example (X : C) :
    (∃ g, γ.component k C g X) ↔
      γ.objectDegrees X * (γ.objectDegrees X)⁻¹ ⊆ {1} := by
  rw [γ.exists_component_iff_neutral_tensor_rightDual,γ.component_iff_objectDegrees,
    γ.objectDegrees_tensor,γ.objectDegrees_rightDual]

-- Even across unrelated fields, a transported grading preserves support.
example (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (X : C) :
    (γ.transport l F).objectDegrees (F.obj X) = γ.objectDegrees X := by
  let := F.additive_of_preserves_binary_products
  simpa using γ.objectDegrees_map (MonoidHom.id G) (γ.transport l F) F
    ((γ.transport_eq_iff _ F).mp rfl) X

-- A comparison only of the underlying objects gives a subgroup identity.
example [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]
    {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
    {B : D} [MonObj B] (hb : IsConnectedEtaleAlgebraObject l B) (e : F.obj A ≅ B) (p : G →* H) :
    hb.degreeSupport ((γ.transport l F).coarsen p) = (ha.degreeSupport γ).map p := by
  let := F.additive_of_preserves_binary_products
  have eq : hb.degreeSupport (γ.transport l F) = ha.degreeSupport γ := by
    simpa using ha.degreeSupport_map γ (MonoidHom.id G) _ F ((γ.transport_eq_iff _ F).mp rfl) hb e
  rw [hb.degreeSupport_coarsen,eq]

#print axioms FusionGrading.objectDegrees_finite
#print axioms FusionGrading.objectDegrees_nonempty_iff
#print axioms FusionGrading.mem_objectDegrees_iff
#print axioms FusionGrading.component_iff_objectDegrees
#print axioms FusionGrading.objectDegrees_biproduct
#print axioms FusionGrading.objectDegrees_coarsen
#print axioms FusionGrading.objectDegrees_map
#print axioms FusionGrading.objectDegrees_tensor
#print axioms FusionGrading.objectDegrees_pairing
#print axioms FusionGrading.objectDegrees_rightDual
#print axioms FusionGrading.objectDegrees_leftDual
#print axioms FusionGrading.component_of_tensor_mem_right
#print axioms FusionGrading.component_of_mem_left_tensor
#print axioms FusionGrading.component_of_tensor_rightDual
#print axioms IsConnectedEtaleAlgebraObject.coe_degreeSupport
#print axioms IsConnectedEtaleAlgebraObject.degreeSupport_mono
#print axioms IsConnectedEtaleAlgebraObject.degreeSupport_coarsen
#print axioms IsConnectedEtaleAlgebraObject.degreeSupport_map
