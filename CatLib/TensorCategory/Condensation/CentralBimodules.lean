/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:16:38 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.TensorCategory.Module.BimoduleComposition
public import CatLib.TensorCategory.Module.DualCenterAction

/-! # Free central modules and their action

For a commutative central algebra `L` in `Z(C)`, write `A = U(L)`.
The negative bimodule lift sends the free right module `Z ⊗ L` to
the bimodule representing central translation by `Z` on `C_A`.
See EGNO, *Tensor Categories*, Theorem 8.12.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory MonoidalLeftAction Limits
open scoped CategoryTheory.Obj MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (L : Mon C) [IsCommMonObj L.X]

/-- The lift to bimodules for the negative crossing uses the left action `r ∘ c⁻¹_{M,L}`. -/
def negativeBimoduleLift : RightModules L.X ⥤ Bimod L L := by
  let c := commutative_reverse L.X
  letI := reverseBraiding C
  letI := c
  exact toBraidedBimod L

/-- For the tensor `⊗₋`, the negative bimodule lift preserves the relative product. -/
@[instance_reducible] def negativeBimoduleLiftMonoidal [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] :
    letI := negativeMonoidal L.X
    (negativeBimoduleLift L).Monoidal := by
  let c := commutative_reverse L.X
  letI := reverseBraiding C
  letI := c
  exact toBraidedBimodMonoidal L

/-- On the free module `Z ⊗ L`, the negative left action moves `L` past
`Z` and then multiplies the two copies of `L`. -/
theorem negativeFree_actLeft (Z : C) :
    ((negativeBimoduleLift L).obj ((rightModuleMonad L.X).free.obj Z)).actLeft =
      (α_ L.X Z L.X).inv ≫ (β_ Z L.X).inv ▷ L.X ≫ (α_ Z L.X L.X).hom ≫ Z ◁ MonObj.mul (X := L.X) := by
  change (β_ (Z ⊗ L.X) L.X).inv ≫ (α_ Z L.X L.X).hom ≫ Z ◁ MonObj.mul = _
  rw [braiding_tensor_left_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, IsCommMonObj.mul_comm']
end RightModules

namespace CentralAlgebra
variable {C : Type*} [Category* C] [MonoidalCategory C] (L : Mon (Center C)) [IsCommMonObj L.X]
local notation "A" => Functor.obj (Functor.mapMon (Center.forget C)) L

/-- Forgetting the half-braiding of a negative bimodule gives an
`(A,A)`-bimodule in `C` for `A = U(L)`. -/
def toBimodule : RightModules L.X ⥤ Bimod (A) (A) :=
  RightModules.negativeBimoduleLift L ⋙ Bimodule.map (Center.forget C) L L

/-- The bimodule associated to the free module `Z ⊗ L` represents the
equivariant endofunctor `m ↦ Z ⊙ m` on right `A`-modules. -/
def freeBimoduleIso (Z : Center C) :
    (toBimodule L).obj ((rightModuleMonad L.X).free.obj Z) ≅
      (ModuleFunctor.centralTranslation (M := RightModules (A).X) Z).representingBimodule := by
  apply Bimod.isoOfIso (Iso.refl (Z.1 ⊗ L.X.1))
  · let P := (RightModules.negativeBimoduleLift L).obj ((rightModuleMonad L.X).free.obj Z)
    change (𝟙 _ ≫ P.actLeft.f) ≫ 𝟙 _ = L.X.1 ◁ 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id, whiskerLeft_id, Category.id_comp]
    have w := congrArg Center.Hom.f (RightModules.negativeFree_actLeft L Z)
    refine w.trans ?_
    have b : ((β_ Z L.X).inv).f = (Z.2.β L.X.1).inv := by
      apply (cancel_mono (Z.2.β L.X.1).hom).mp
      rw [Iso.inv_hom_id]
      exact congrArg Center.Hom.f (Iso.inv_hom_id (β_ Z L.X))
    simp only [Center.comp_f, Center.whiskerRight_f, Center.whiskerLeft_f,
      Center.associator_inv_f, Center.associator_hom_f, b]
    change _ = (Functor.LaxLeftLinear.μₗ (ModuleFunctor.centralTranslation Z).toFunctor
      (A).X (RightModules.regular (A).X)).f ≫ (𝟙 Z.1 ⊗ₘ (𝟙 _ ≫ (MonObj.mul (X := L.X)).f))
    rw [ModuleFunctor.centralTranslation_lineator]
    simp only [centralActionIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
    change _ = (((α_ L.X.1 Z.1 L.X.1).inv ≫ ((Z.2.β L.X.1).inv ⊗ₘ 𝟙 L.X.1)) ≫ (α_ Z.1 L.X.1 L.X.1).hom) ≫ _
    simp
  · change (𝟙 _ ≫ (α_ Z.1 L.X.1 L.X.1).hom ≫ Z.1 ◁ (MonObj.mul (X := L.X)).f) ≫ 𝟙 _ =
      𝟙 _ ▷ _ ≫ (α_ Z.1 L.X.1 L.X.1).hom ≫ Z.1 ◁ (𝟙 _ ≫ (MonObj.mul (X := L.X)).f)
    simp

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- A central module acts on ordinary modules by tensoring with its underlying bimodule. -/
def actionFamily : RightModules L.X ⥤ ModuleFunctor C (RightModules (A).X) (RightModules (A).X) :=
  toBimodule L ⋙ tensorByBimodule.representation (A) (A)

/-- Tensoring by the free central bimodule is central translation as a module functor. -/
def freeActionIso (Z : Center C) [HasLeftDual Z.1] :
    tensorByBimodule.moduleFunctor ((toBimodule L).obj ((rightModuleMonad L.X).free.obj Z)) ≅
      ModuleFunctor.centralTranslation (M := RightModules (A).X) Z := by
  let G := ModuleFunctor.centralTranslation (M := RightModules (A).X) Z
  let := (actionDualAdjunction (RightModules (A).X) (ᘁZ.1) Z.1).isLeftAdjoint
  letI : PreservesColimitsOfShape WalkingParallelPair G.toFunctor :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (actionLeft (RightModules (A).X) Z.1))
  exact (tensorByBimodule.representation (A) (A)).mapIso (freeBimoduleIso L Z) ≪≫ G.eilenbergWatts

/-- For separable `L`, the action preserves every full subcategory closed
under `X ⊙ (−)` and subobjects. Each acting module is a retract of a free one. -/
theorem action_closed [LeftRigidCategory C] (sep : IsSeparableAlgebraObject L.X)
    (P : ObjectProperty (RightModules (A).X)) [P.IsClosedUnderSubobjects]
    (closed : ∀ (X : C) (m : RightModules (A).X), P m → P (X ⊙ₗ m))
    (Y : RightModules L.X) (m : P.FullSubcategory) : P (((actionFamily L).obj Y).toFunctor.obj m.obj) := by
  obtain ⟨r⟩ := RightModules.nonempty_freeRetract sep Y
  let V := actionFamily L ⋙ ModuleFunctor.forget ⋙ (evaluation _ _).obj m.obj
  let e := (ModuleFunctor.forget.mapIso (freeActionIso L Y.A)).app m.obj
  let f := (r.map V).i ≫ e.hom
  exact P.prop_of_mono f (closed Y.A.1 m.obj m.property)
end CentralAlgebra

end CatLib
