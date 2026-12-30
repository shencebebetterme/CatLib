/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:25:07 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RestrictLeft
public import CatLib.FusionCategory.Unitarity.BimodulePresentation
public import CatLib.FusionCategory.Unitarity.RightReplacement
public import CatLib.FusionCategory.Unitarity.TensorRealization
public import CatLib.FusionCategory.Unitarity.TensorReduction

/-! # Unitary models of arbitrary linear tensor functors

For a tensor functor from C to D, use D as a C-D bimodule. Present its
two commuting actions on a single C*-category, then unitarize the
comparison over the right regular action. The left lineator supplies
the correction of the original tensor functor at each object.
-/

@[expose] public section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Modules
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

universe v

private theorem unitary_model_common_hom {C D : Type*} [Category.{v} C] [Category.{v} D]
    [UFC C] [UFC D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] :
    IsUnitarizable F := by
  let M := FiniteSemisimpleBimoduleCategory.ofFunctor ℂ F
  obtain ⟨P⟩ := BimodulePresentation.nonempty M
  let N := P.model
  let := UnitaryFusionCategory.reverseTensor D
  let := RestrictAction.action F D
  let := RestrictAction.bimodule F D D
  let := DaggerAction.regularRight D
  let := regularRightLinearModuleCategory ℂ D
  let : LinearModuleCategory Dᴹᵒᵖ N.carrier ℂ := N.toFinite.rightModule
  let H : BimoduleFunctor C D D N.carrier := P.comparison.functor
  let : H.toFunctor.IsEquivalence :=
    inferInstanceAs P.comparison.toEquivalence.functor.IsEquivalence
  obtain ⟨G,_,_,h,r⟩ := H.exists_unitary_right
    (IsMultifusionCategory.semisimple (k := ℂ)) N.semisimple
  exact of_right_realization F P.interchange G h r

variable {C D : Type*} [Category* C] [Category* D] [UFC C] [UFC D]

/-- Every complex-linear tensor functor between unitary fusion categories
is monoidally isomorphic to a unitary tensor functor. -/
theorem unitary_model (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] :
    IsUnitarizable F :=
  tensor_reduction (fun G => unitary_model_common_hom G) F

/-- Retain the linear structure and the monoidal comparison on the chosen replacement. -/
theorem replace_tensor (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (i : F ≅ G),
      G.Additive ∧ G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G := by
  obtain ⟨G,m,i,c,u⟩ := isUnitarizable_iff.mp (unitary_model F)
  exact ⟨G,m,i,Functor.additive_of_iso i,Functor.linear_of_iso ℂ i,c,u⟩

/-- The same replacement preserves a given braiding. -/
theorem replace_braided_tensor [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : G.Braided) (i : F ≅ G),
      G.Additive ∧ G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G := by
  obtain ⟨G,m,i,a,l,c,u⟩ := replace_tensor F
  exact ⟨G,{ m, Functor.LaxBraided.ofNatIso i with },i,a,l,c,u⟩

end CatLib.Unitary
