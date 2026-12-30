/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:47:49 +08:00
-/
module

public import CatLib.FusionCategory.TransparentDescent
public import CatLib.TensorCategory.Condensation.AugmentedQuotient

/-! # Character of the monoidal projection onto transparent descent -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

private theorem balance_at_unit {D : Type*} [Category* D] [MonoidalCategory D]
    {X Y : D} [MonObj X] (q : X ⟶ Y) (χ : X ⟶ 𝟙_ D)
    (b : MonObj.mul ≫ q = (X ◁ χ ≫ (ρ_ X).hom) ≫ q) :
    q = χ ≫ MonObj.one ≫ q := by
  have h := congrArg (fun v => MonObj.one (X := X) ▷ X ≫ v) b
  rw [MonObj.one_mul_assoc,Category.assoc,← whisker_exchange_assoc,
    rightUnitor_naturality_assoc,← unitors_equal,leftUnitor_naturality_assoc] at h
  exact (cancel_epi (λ_ X).hom).mp h

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {A : C} [MonObj A] [IsCommMonObj A]
    (tr : ∀ X : C, Centralizes X A) (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)

local notation "E" => augmentedEquivalence F tr ha dom χ dim
local notation "t" => RightModules.augmentedMonadAction F (Mon.mk A) χ

/-- The universal quotient map into the category realized by the
augmented equivalence. -/
def augmentedProjection : forget A ⋙ F ⟶ (E).equiv.functor where
  app M := (t).quotient M.obj
  naturality _ _ f := ((t).quotient_map f.hom).symm

local notation "q" => augmentedProjection F tr ha dom χ dim

instance augmentedProjection_epi (M : LocalModules A) : Epi ((q).app M) :=
  inferInstanceAs (Epi ((t).quotient M.obj))

instance augmentedProjection_monoidal : NatTrans.IsMonoidal (q) := by
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  let := RightModules.braidedOfTransparent A tr
  let : (RightModules.augmentedExtension F (Mon.mk A) χ).Braided :=
    RightModules.augmentedExtensionBraided F (CommMon.mk A) tr
      (dom.transparent_image F tr) χ ha.1.2
  let p : (rightModuleMonad A).forget ⋙ F ⟶ RightModules.augmentedExtension F (Mon.mk A) χ :=
    RightModules.augmentedQuotient F (CommMon.mk A) χ
  have : NatTrans.IsMonoidal p := RightModules.augmentedQuotient_monoidal F (CommMon.mk A) χ
    tr (dom.transparent_image F tr) ha.1.2
  have e : (q) = (Functor.associator (IsLocalModule A).ι (rightModuleMonad A).forget F).hom ≫
      Functor.whiskerLeft (IsLocalModule A).ι p := by
    ext M
    change (t).quotient M.obj =
      𝟙 _ ≫ (RightModules.augmentedQuotient F (CommMon.mk A) χ).app M.obj
    rw [Category.id_comp,RightModules.augmentedQuotient_app]
    rfl
  rw [e]
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (IsLocalModule A).ι (rightModuleMonad A).forget F).hom ≫
      Functor.whiskerLeft (IsLocalModule A).ι p))

/-- Evaluating the projection at the regular module recovers the
character, with the unit comparison of the descended functor. -/
theorem augmentedProjection_unit :
    (q).app (𝟙_ (LocalModules A)) = χ.hom ≫ ε (E).equiv.functor := by
  have b := (RightModules.image_balance_iff F (Mon.mk A) χ
    (𝟙_ (RightModules A)) _).mp ((t).balance _)
  rw [RightModules.scalarAction_app] at b
  rw [← NatTrans.IsMonoidal.unit (τ := q),comp_ε,forget_ε]
  exact balance_at_unit (X := (F.mapMon.obj (Mon.mk A)).X)
    ((t).quotient (𝟙_ (RightModules A))) χ.hom b

end CatLib.LocalModules
