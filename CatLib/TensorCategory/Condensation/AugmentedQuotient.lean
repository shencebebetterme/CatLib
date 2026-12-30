/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:32:52 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedBraiding

/-! # The monoidal quotient for an augmented extension

Given a character of the image of a commutative algebra, the quotient onto
scalar extension is monoidal. It thus induces an algebra homomorphism on
every algebra in the module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [HasCoequalizers C] [HasCoequalizers D]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

section Scalar
variable (B : Mon D) [IsCommMonObj B.X] (χ : B ⟶ Mon.trivial D)
local notation "s" => scalarAction B χ
local notation "L" => FunctorMonadAction.extension (s)
local notation "U" => Monad.forget (rightModuleMonad B.X)

/-- The natural projection to the fiber at a character. -/
def scalarQuotient : (U) ⟶ (L) where
  app M := (s).quotient M
  naturality _ _ f := ((s).quotient_map f).symm

/-- The projection to the fiber respects units and tensor products. -/
theorem scalarQuotient_monoidal (sep : IsSeparableAlgebraObject B.X) :
    letI := scalarExtensionMonoidal B χ sep
    NatTrans.IsMonoidal (scalarQuotient B χ) := by
  let := scalarExtensionMonoidal B χ sep
  constructor
  · change (MonObj.one (X := B.X) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ (s).quotient (𝟙_ (RightModules B.X)) = ε L
    apply (cancel_mono (Functor.OplaxMonoidal.η L)).mp
    rw [Category.id_comp,Category.comp_id,Category.assoc,quotient_scalarExtension_η,
      IsMonHom.one_hom,ε_η]
    rfl
  · intro M N
    rw [forget_tensorator]
    change tensorQuotient M N ≫ (s).quotient (M ⊗ N) =
      ((s).quotient M ⊗ₘ (s).quotient N) ≫ μ (L) M N
    erw [← quotient_scalarExtension_δ, Category.assoc, Category.assoc, δ_μ, Category.comp_id]

end Scalar

variable (F : C ⥤ D) [F.Braided] (A : CommMon C)
local instance : IsCommMonObj A.toMon.X := A.comm
local instance : IsCommMonObj (F.mapMon.obj A.toMon).X := (F.mapCommMon.obj A).comm
local notation "G" => laxImage F A.toMon
local notation "V" => Monad.forget (rightModuleMonad A.toMon.X)
local notation "U" => Monad.forget (rightModuleMonad (Mon.X (F.mapMon.obj A.toMon)))

/-- Base change commutes with forgetting the module structure. -/
def imageForgetIso : (V) ⋙ F ≅ (G) ⋙ (U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl)

instance imageForgetIso_monoidal : NatTrans.IsMonoidal (imageForgetIso F A).hom where
  unit := by
    rw [comp_ε,comp_ε]
    change (ε F ≫ F.map (_ ≫ (𝟙 _ ≫ 𝟙 _))) ≫ 𝟙 _ =
      (_ ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _
    simp
    rfl
  tensor M N := by
    rw [comp_μ,comp_μ,forget_tensorator,forget_tensorator]
    change (_ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫
      tensorQuotient ((G).obj M) ((G).obj N) ≫ (laxImageTensorator F A M N).f
    rw [quotient_laxImageTensorator,Category.comp_id,id_tensorHom_id,Category.id_comp]
    rfl

variable (χ : F.mapMon.obj A.toMon ⟶ Mon.trivial D)

/-- The universal projection for the augmented extension, before passing
to local modules. -/
def augmentedQuotient : (V) ⋙ F ⟶ augmentedExtension F A.toMon χ :=
  (imageForgetIso F A).hom ≫
    Functor.whiskerLeft (G) (scalarQuotient (F.mapMon.obj A.toMon) χ) ≫
    (augmentedImageComparison F A.toMon χ).hom

omit [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)] in
@[simp] theorem augmentedQuotient_app (M : RightModules A.X) :
    (augmentedQuotient F A χ).app M = (augmentedMonadAction F A.toMon χ).quotient M := by
  change 𝟙 _ ≫ _ ≫ (augmentedImageIso F A.toMon χ M).hom = _
  rw [Category.id_comp]
  exact quotient_augmentedImageIso F A.toMon χ M

variable [PreservesColimitsOfShape WalkingParallelPair F]

/-- The universal projection is monoidal for the descended tensor structure. -/
theorem augmentedQuotient_monoidal (tr : ∀ X : C, Centralizes X A.X)
    (tr' : ∀ Y : D, Centralizes Y (F.obj A.X)) (sep : IsSeparableAlgebraObject A.X) :
    letI := braidedOfTransparent A.toMon.X tr
    letI := augmentedExtensionBraided F A tr tr' χ sep
    NatTrans.IsMonoidal (augmentedQuotient F A χ) := by
  let := braidedOfTransparent A.toMon.X tr
  let := braidedOfTransparent (F.mapMon.obj A.toMon).X tr'
  let := laxImageBraidedOfTransparent F A tr tr'
  let := scalarExtensionBraided (F.mapMon.obj A.toMon) χ tr' (sep.map F A.X)
  let := scalarQuotient_monoidal (F.mapMon.obj A.toMon) χ (sep.map F A.X)
  let e := augmentedImageComparison F A.toMon χ
  let := Functor.Monoidal.transport e
  let := Functor.Monoidal.natTransIsMonoidal_of_transport e
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((imageForgetIso F A).hom ≫
      Functor.whiskerLeft (G) (scalarQuotient (F.mapMon.obj A.toMon) χ) ≫ e.hom))

end CatLib.RightModules
