/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:21:31 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleConjugation
public import CatLib.TensorCategory.Center.RelativePushLift

/-! # The right center action on bimodule endofunctors

Right translations act on the bimodule as a left action of the reversed
tensor category. Pushing along the right action on the dual identifies the
right central translations, with their lineators, in the relative center.
Bimodule conjugation intertwines the two actions.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963–R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 2048
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory k C D)

/-- The right center acts on bimodule endofunctors in functional order. -/
def rightCentralEndofunctor :
    Center Dᴹᵒᵖ ⥤ (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ :=
  RelativeCenter.push M.rightActionDual ⋙ M.fromRelativeCenter

instance : M.rightCentralEndofunctor.Monoidal := by
  unfold rightCentralEndofunctor
  infer_instance

@[simp] theorem rightCentralEndofunctor_obj (Z : Center Dᴹᵒᵖ) :
    (M.rightCentralEndofunctor.obj Z).unmop.toFunctor =
      MonoidalRightAction.actionRight M.carrier Z.1.unmop := rfl

theorem rightCentralEndofunctor_map {Z W : Center Dᴹᵒᵖ} (f : Z ⟶ W) (m : M.carrier) :
    (M.rightCentralEndofunctor.map f).unmop.hom.app m = f.f ⊵ₗ m := rfl

theorem rightCentralEndofunctor_tensor (Z W : Center Dᴹᵒᵖ) (m : M.carrier) :
    (μ M.rightCentralEndofunctor Z W).unmop.hom.app m = (αₗ Z.1 W.1 m).inv := by
  let G := RelativeCenter.push M.rightActionDual
  change (μ M.fromRelativeCenter (G.obj Z) (G.obj W)).unmop.hom.app m ≫
    (αₗ Z.1 W.1 m).inv = _
  erw [fromRelativeCenter_tensor, Category.id_comp]

variable {M} {N : FiniteSemisimpleBimoduleCategory k C D}
    (T : BimoduleFunctor C D M.carrier N.carrier)
local notation "X" Z:max => unmop (M.rightCentralEndofunctor.obj Z)
local notation "Y" Z:max => unmop (N.rightCentralEndofunctor.obj Z)

/-- The right lineator also intertwines left translation, by the interchange law. -/
def rightCentralEndofunctorIso (Z : Center Dᴹᵒᵖ) :
    T.comp (Y Z) ≅ (X Z).comp T := by
  let i := ModuleFunctor.centralTranslationCrossing Z T.asRight
  refine BimoduleFunctor.isoMk (ModuleFunctor.forget.mapIso i) ?_ i.hom.comm
  intro c m
  exact (Category.assoc _ _ _).trans (T.interchange c m Z.1.unmop)

variable [T.toFunctor.IsEquivalence]

/-- Conjugation carries a right central translation to the one on the target. -/
def conjugateRight (Z : Center Dᴹᵒᵖ) : Y Z ≅ T.conjugation.functor.obj (X Z) :=
  T.conjugationIso (rightCentralEndofunctorIso T Z)

/-- Right central translations are natural in the right central object. -/
def conjugateRightCentral :
    N.rightCentralEndofunctor ≅
      M.rightCentralEndofunctor ⋙ (reversedEquivalence T.conjugation).functor :=
  NatIso.ofComponents (fun Z => (conjugateRight T Z).mop) (by
    intro Z W f
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext n
    exact ModuleFunctor.conjugateTranslation_natural T.rightEquivalence f n)

/-- The comparison is monoidal for the reversed tensor product. -/
instance conjugateRightCentral_monoidal : (conjugateRightCentral T).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro Z W
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext n
  let m := T.inverse.toFunctor.obj n
  let b := T.toFunctor.obj (W.1 ⊙ₗ m)
  change (μ N.rightCentralEndofunctor Z W).unmop.hom.app n ≫ (conjugateRight T (Z ⊗ W)).hom.hom.app n =
    (Z.1 ⊴ₗ (conjugateRight T W).hom.hom.app n ≫ (conjugateRight T Z).hom.hom.app b) ≫
    (ModuleFunctor.conjugationTensorIso T.rightEquivalence (ModuleFunctor.centralTranslation W)
      (ModuleFunctor.centralTranslation Z)).hom.hom.app n ≫
      T.toFunctor.map ((μ M.rightCentralEndofunctor Z W).unmop.hom.app m)
  erw [rightCentralEndofunctor_tensor, rightCentralEndofunctor_tensor, Category.assoc,
    ModuleFunctor.conjugationTensorIso_app]
  exact ModuleFunctor.conjugateTranslation_tensor T.rightEquivalence Z W n

end CatLib.FiniteSemisimpleBimoduleCategory
