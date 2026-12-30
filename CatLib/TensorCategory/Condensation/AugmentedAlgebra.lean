/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:36:27 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedQuotient
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # The algebra obtained from a commutative extension by descent -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [HasCoequalizers C] [HasCoequalizers D]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (F : C ⥤ D) [F.Braided] [PreservesColimitsOfShape WalkingParallelPair F]
    {A B : C} [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (u : A ⟶ B) [IsMonHom u] (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (tr : ∀ X : C, Centralizes X A) (tr' : ∀ Y : D, Centralizes Y (F.obj A))
    (sep : IsSeparableAlgebraObject A)
local notation "t" => augmentedMonadAction F (Mon.mk A) χ
local notation "L" => LocalModules.fromExtension u


/-- Apply the augmented tensor functor to the algebra of the extension. -/
def descendedAlgebra : Mon D := by
  letI := braidedOfTransparent A tr
  letI : (augmentedExtension F (Mon.mk A) χ).Braided :=
    augmentedExtensionBraided F (CommMon.mk A) tr tr' χ sep
  exact ((IsLocalModule A).ι ⋙ augmentedExtension F (Mon.mk A) χ).mapMon.obj (L).toMon

/-- The monoidal projection makes descent a quotient of the image algebra. -/
def descentProjection :
    F.mapMon.obj (Mon.mk B) ⟶ descendedAlgebra F u χ tr tr' sep := by
  letI := braidedOfTransparent A tr
  letI : (augmentedExtension F (Mon.mk A) χ).Braided :=
    augmentedExtensionBraided F (CommMon.mk A) tr tr' χ sep
  let p : (rightModuleMonad A).forget ⋙ F ⟶ augmentedExtension F (Mon.mk A) χ :=
    augmentedQuotient F (CommMon.mk A) χ
  letI : NatTrans.IsMonoidal p := augmentedQuotient_monoidal F (CommMon.mk A) χ tr tr' sep
  let d : Under (CommMon.mk A) := Under.mk
    (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk B) {hom := u})
  let j := (LocalModules.fromExtensionIso d).inv.right.hom
  let q := (Functor.associator (IsLocalModule A).ι (rightModuleMonad A).forget F).hom ≫
    Functor.whiskerLeft (IsLocalModule A).ι p
  letI : NatTrans.IsMonoidal q := by unfold q; infer_instance
  exact F.mapMon.map j ≫
    (Functor.mapMonCompIso (F := LocalModules.forget A) (G := F)).inv.app (L).toMon ≫
    (Functor.mapMonNatTrans q).app (L).toMon

@[simp] theorem descentProjection_hom :
    (descentProjection F u χ tr tr' sep).hom = (t).quotient (L).X.obj := by
  change F.map (𝟙 B) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (augmentedQuotient F (CommMon.mk A) χ).app (L).X.obj = _
  rw [F.map_id,Category.id_comp,Category.id_comp,Category.id_comp,augmentedQuotient_app]
  rfl

instance descentProjection_epi : Epi (descentProjection F u χ tr tr' sep).hom := by
  rw [descentProjection_hom]
  infer_instance

instance descentProjection_tensor_epi :
    Epi ((descentProjection F u χ tr tr' sep).hom ⊗ₘ
      (descentProjection F u χ tr tr' sep).hom) := by
  rw [descentProjection_hom,MonoidalCategory.tensorHom_def]
  let M := (L).X.obj
  let f := F.map M.a
  let g := (t).act.app M.A
  change Epi ((tensorRight (F.obj M.A)).map (coequalizer.π f g) ≫
    (tensorLeft (coequalizer f g)).map (coequalizer.π f g))
  infer_instance

end CatLib.RightModules
