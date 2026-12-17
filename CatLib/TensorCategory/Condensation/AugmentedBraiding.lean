/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:32:09 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedTensor
public import CatLib.TensorCategory.Condensation.AugmentedComparison
public import CatLib.TensorCategory.Condensation.BraidedBaseChange

/-! # Braided tensor extension to modules over a transparent algebra -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory BraidedCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Scalar
variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] (A : Mon D)
    [IsCommMonObj A.X] [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)] (χ : A ⟶ Mon.trivial D)
    (tr : ∀ X : D, Centralizes X A.X) (sep : IsSeparableAlgebraObject A.X)
local notation "s" => scalarAction A χ
local notation "L" => FunctorMonadAction.extension (s)

include sep in
/-- The scalar extension is braided when A is transparent. -/
@[instance_reducible] def scalarExtensionBraided :
    letI := braidedOfTransparent A.X tr
    (L).Braided := by
  letI := braidedOfTransparent A.X tr
  letI := scalarExtensionMonoidal A χ sep
  refine { toMonoidal := inferInstance, braided := ?_ }
  intro M N
  apply (cancel_epi (δ (L) M N)).mp
  rw [δ_μ_assoc]
  apply (cancel_mono (δ (L) N M)).mp
  simp only [Category.assoc, μ_δ, Category.comp_id]
  apply (cancel_epi ((s).quotient (M ⊗ N))).mp
  apply (cancel_epi (tensorQuotient M N)).mp
  change _ ≫ _ ≫ (s).map (β_ M N).hom ≫ δ (L) N M =
    _ ≫ _ ≫ δ (L) M N ≫ (β_ ((L).obj M) ((L).obj N)).hom
  rw [(s).quotient_map_assoc]
  change _ ≫ (β_ M N).hom.f ≫ _ = _
  rw [quotient_braiding_of_transparent_assoc A.X tr M N, quotient_scalarExtension_δ,
    quotient_scalarExtension_δ_assoc]
  exact (braiding_naturality ((s).quotient M) ((s).quotient N)).symm

end Scalar

section BaseChange
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (F : C ⥤ D) [F.Braided] [PreservesColimitsOfShape WalkingParallelPair F] (A : CommMon C)
    (tr : ∀ X : C, Centralizes X A.X) (tr' : ∀ Y : D, Centralizes Y (F.obj A.X))
local instance : IsCommMonObj A.toMon.X := A.comm
local instance : IsCommMonObj (F.mapMon.obj A.toMon).X := (F.mapCommMon.obj A).comm
local notation "G" => laxImage F A.toMon

/-- The module base-change tensorator preserves the descended braidings. -/
@[instance_reducible] def laxImageBraidedOfTransparent :
    letI := braidedOfTransparent A.toMon.X tr
    letI := braidedOfTransparent (F.mapMon.obj A.toMon).X tr'
    (G).Braided := by
  letI := braidedOfTransparent A.toMon.X tr
  letI := braidedOfTransparent (F.mapMon.obj A.toMon).X tr'
  letI := laxImageMonoidal F A
  refine { toMonoidal := inferInstance, braided := ?_ }
  intro M N
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient ((G).obj M) ((G).obj N))).mp
  change _ ≫ (laxImageTensorator F A M N).f ≫ F.map (β_ M N).hom.f =
    _ ≫ (β_ ((G).obj M) ((G).obj N)).hom.f ≫ (laxImageTensorator F A N M).f
  rw [quotient_laxImageTensorator_assoc, ← F.map_comp, quotient_braiding_of_transparent A.toMon.X tr,
    F.map_comp, Functor.LaxBraided.braided_assoc, quotient_braiding_of_transparent_assoc (F.mapMon.obj A.toMon).X tr',
    quotient_laxImageTensorator]
  rfl

/-- A character of F(A) gives a braided tensor extension to A-modules
when A is transparent and separable and F(A) is transparent in the target. -/
@[instance_reducible] def augmentedExtensionBraided (χ : F.mapMon.obj A.toMon ⟶ Mon.trivial D)
    (sep : IsSeparableAlgebraObject A.toMon.X) :
    letI := braidedOfTransparent A.toMon.X tr
    (augmentedExtension F A.toMon χ).Braided := by
  letI := braidedOfTransparent A.toMon.X tr
  letI := braidedOfTransparent (F.mapMon.obj A.toMon).X tr'
  letI := laxImageBraidedOfTransparent F A tr tr'
  letI := scalarExtensionBraided (F.mapMon.obj A.toMon) χ tr' (sep.map F A.X)
  let e := augmentedImageComparison F A.toMon χ
  letI := Functor.Monoidal.transport e
  letI := Functor.Monoidal.natTransIsMonoidal_of_transport e
  letI := Functor.LaxBraided.ofNatIso e
  exact { }

end BaseChange
end CatLib.RightModules

