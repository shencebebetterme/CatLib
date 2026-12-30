/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:41:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.MonoidalExtension
public import CatLib.TensorCategory.Condensation.AugmentedQuotient
public import CatLib.TensorCategory.Condensation.FreeTensor

/-! # Monoidal comparison of an augmented extension on free modules -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [HasCoequalizers C] [HasCoequalizers D]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (F : C ⥤ D) [F.Braided] [PreservesColimitsOfShape WalkingParallelPair F]
    (A : CommMon C) (χ : F.mapMon.obj A.toMon ⟶ Mon.trivial D)
attribute [local instance] strongSourceComm

/-- A braided augmented extension factors the original tensor functor through
free modules by a monoidal natural isomorphism. -/
theorem augmentedFreeIso_monoidal (tr : ∀ X : C, Centralizes X A.X)
    (tr' : ∀ Y : D, Centralizes Y (F.obj A.X)) (sep : IsSeparableAlgebraObject A.X) :
    letI := braidedOfTransparent A.toMon.X tr
    letI := augmentedExtensionBraided F A tr tr' χ sep
    NatTrans.IsMonoidal (augmentedFreeIso F A.toMon χ).hom := by
  let := braidedOfTransparent A.toMon.X tr
  let := augmentedExtensionBraided F A tr tr' χ sep
  let : (augmentedMonadAction F A.toMon χ).extension.LaxMonoidal :=
    inferInstanceAs (augmentedExtension F A.toMon χ).LaxMonoidal
  have := augmentedQuotient_monoidal F A χ tr tr' sep
  let T := rightModuleMonad A.toMon.X
  have : T.adj.IsMonoidal := by
    let := T.adj.leftAdjointOplaxMonoidal
    infer_instance
  exact (augmentedMonadAction F A.toMon χ).factorIso_monoidal
    (augmentedQuotient F A χ) (augmentedQuotient_app F A χ)

private theorem balance_at_unit {D : Type*} [Category* D] [MonoidalCategory D]
    {X Y : D} [MonObj X] (q : X ⟶ Y) (χ : X ⟶ 𝟙_ D)
    (b : MonObj.mul ≫ q = (X ◁ χ ≫ (ρ_ X).hom) ≫ q) :
    q = χ ≫ MonObj.one ≫ q := by
  have h := congrArg (fun v => MonObj.one (X := X) ▷ X ≫ v) b
  rw [MonObj.one_mul_assoc,Category.assoc,← whisker_exchange_assoc,
    rightUnitor_naturality_assoc,← unitors_equal,leftUnitor_naturality_assoc] at h
  exact (cancel_epi (λ_ X).hom).mp h

open Functor.LaxMonoidal
set_option backward.defeqAttrib.useBackward true

/-- The projection at the regular module is evaluation by the given
character, followed by the monoidal unit comparison. -/
theorem augmentedQuotient_unit (tr : ∀ X : C, Centralizes X A.X)
    (tr' : ∀ Y : D, Centralizes Y (F.obj A.X)) (sep : IsSeparableAlgebraObject A.X) :
    letI := braidedOfTransparent A.toMon.X tr
    letI := augmentedExtensionBraided F A tr tr' χ sep
    (augmentedMonadAction F A.toMon χ).quotient (𝟙_ (RightModules A.toMon.X)) =
      χ.hom ≫ ε (augmentedExtension F A.toMon χ) := by
  let := braidedOfTransparent A.toMon.X tr
  let := augmentedExtensionBraided F A tr tr' χ sep
  let t := augmentedMonadAction F A.toMon χ
  let M := 𝟙_ (RightModules A.toMon.X)
  have b := (image_balance_iff F A.toMon χ M _).mp (t.balance M)
  rw [scalarAction_app] at b
  have := augmentedQuotient_monoidal F A χ tr tr' sep
  have e := NatTrans.IsMonoidal.unit (τ := augmentedQuotient F A χ)
  have one : ε (rightModuleMonad A.toMon.X).forget = MonObj.one (X := A.toMon.X) := by
    change MonObj.one (X := A.toMon.X) ≫ (𝟙 _ ≫ 𝟙 _) = _
    simp
  rw [comp_ε,one,augmentedQuotient_app] at e
  rw [← e]
  exact balance_at_unit (X := (F.mapMon.obj A.toMon).X) (t.quotient M) χ.hom b

/-- Evaluating the free comparison on the free-forgetful counit recovers
the character, with no equality of global dimensions required. -/
theorem augmentedFreeIso_counit (tr : ∀ X : C, Centralizes X A.X)
    (tr' : ∀ Y : D, Centralizes Y (F.obj A.X)) (sep : IsSeparableAlgebraObject A.X) :
    letI := braidedOfTransparent A.toMon.X tr
    letI := augmentedExtensionBraided F A tr tr' χ sep
    (augmentedFreeIso F A.toMon χ).inv.app A.toMon.X ≫
      (augmentedExtension F A.toMon χ).map ((rightModuleMonad A.toMon.X).adj.counit.app
        (𝟙_ (RightModules A.toMon.X))) =
      χ.hom ≫ ε (augmentedExtension F A.toMon χ) := by
  let := braidedOfTransparent A.toMon.X tr
  let := augmentedExtensionBraided F A tr tr' χ sep
  let t := augmentedMonadAction F A.toMon χ
  let M := 𝟙_ (RightModules A.toMon.X)
  let T := rightModuleMonad A.toMon.X
  rw [← augmentedQuotient_unit F A χ tr tr' sep]
  change (F.map (T.η.app M.A) ≫ t.quotient (T.free.obj M.A)) ≫
      t.map (T.adj.counit.app M) = t.quotient M
  rw [Category.assoc,t.quotient_map,← Category.assoc,← F.map_comp]
  change F.map (T.η.app M.A ≫ T.map (𝟙 M.A) ≫ M.a) ≫ t.quotient M = t.quotient M
  rw [T.map_id,Category.id_comp,M.unit]
  erw [F.map_id M.A,Category.id_comp]

end CatLib.RightModules
