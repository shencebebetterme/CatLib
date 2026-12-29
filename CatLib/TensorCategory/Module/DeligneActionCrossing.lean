/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:57:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePrecomposition
public import CatLib.TensorCategory.Module.BimoduleCrossingEquivalence
public import CatLib.TensorCategory.Module.BimoduleFunctorLinear
public import CatLib.TensorCategory.Module.DeligneLineator
public import CatLib.TensorCategory.Module.DualLinear

/-! # Restricting equivariant endofunctors to exterior products

A crossing with the exterior products gives a lineator on pure tensors.
Right exactness extends that lineator and the maps commuting with it to
the entire Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open RelativeHalfBraiding
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 3400

theorem CrossingSquare.inv_comm {P : Type*} [Category* P] [MonoidalCategory P] {Z A B : P}
    {a : Z ⊗ A ≅ A ⊗ Z} {b : Z ⊗ B ≅ B ⊗ Z} {f : A ⟶ B} (e : CrossingSquare a b f) :
    f ▷ Z ≫ b.inv = a.inv ≫ Z ◁ f := by
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ← Category.assoc, Iso.comp_inv_eq]
  exact Eq.symm e

namespace DeligneTensorProduct

universe v u
variable {k : Type*} [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Linear k C] [Abelian D] [Linear k D] [Abelian E] [Linear k E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (T : DeligneTensorProduct.{v,u} k C D E) [T.tensor.obj.Monoidal]
    {M : Type u} [Category.{v} M] [MonoidalLeftAction E M]
local notation "J" => T.tensor.obj
local notation "A" => T.tensor.obj ⋙ curriedActionMop E M

/-- Convert a relative half-braiding to the pure-tensor lineator. -/
def exteriorOfCrossing {H : M ⥤ M} (b : RelativeHalfBraiding (A) (mop H)) : ExteriorLineator T H where
  iso P m := ((b.β P).unmop.app m).symm
  left f m := by
    exact congrArg (fun t => t.unmop.app m) (CrossingSquare.inv_comm (a := b.β _) (b := b.β _)
      (f := (A).map f) (b.naturality f))
  right P _ _ g := (b.β P).unmop.inv.naturality g
  assoc P Q m := by
    have e := congrArg (fun t => t.unmop.app m) (CrossingSquare.inv_comm (b.cross_μ P Q))
    let X := (J).obj P
    let Y := (J).obj Q
    let t := (μIso (J) P Q).hom
    change ((αₗ X Y (H.obj m)).inv ≫ t ⊵ₗ H.obj m) ≫
      (b.β (P ⊗ Q)).inv.unmop.app m =
      ((((𝟙 _ ≫ X ⊴ₗ (b.β Q).inv.unmop.app m) ≫ 𝟙 _) ≫
        (b.β P).inv.unmop.app (Y ⊙ₗ m)) ≫ 𝟙 _) ≫
        H.map ((αₗ X Y m).inv ≫ t ⊵ₗ m) at e
    simpa only [Category.assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc,
      H.map_comp] using! (αₗ X Y (H.obj m)).hom ≫= e

variable [Abelian M] [Linear k M]

variable (M) in
/-- Forget the action away from pure tensors, keeping its crossing there. -/
def restrictDual :
    DualModuleCategory E M k ⥤ RelativeCenter (A) :=
  reversedFunctor (rightExactModuleFunctor E M M k).ι ⋙ ModuleFunctor.toActionCenter E M ⋙
    RelativeCenter.precompose (J) (curriedActionMop E M)

instance : (T.restrictDual M).Monoidal := by unfold restrictDual; infer_instance

instance : (T.restrictDual M).Faithful where
  map_injective h := Quiver.Hom.unmop_inj (ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (congrArg (fun f => f.f.unmop) h)))

variable [LinearModuleCategory E M k]

instance : (T.restrictDual M).Full where
  map_surjective {U V} f := by
    have h (P) := f.comm P
    have eq (P) := (show (((T.restrictDual M).obj U).2.β P).inv ≫ f.f ▷ (A).obj P =
        (A).obj P ◁ f.f ≫ (((T.restrictDual M).obj V).2.β P).inv from by
      rw [← cancel_epi (((T.restrictDual M).obj U).2.β P).hom, Iso.hom_inv_id_assoc,
        ← Category.assoc, ← h P, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    have q : IsModuleNatTrans E
        (show U.unmop.obj.toFunctor ⟶ V.unmop.obj.toFunctor from f.f.unmop) :=
      T.isModuleNatTrans_of_pure (P := U.unmop) (Q := V.unmop) f.f.unmop
        (fun P m => congrArg (fun t => t.unmop.app m) (eq P))
    exact ⟨Quiver.Hom.mop (ObjectProperty.homMk
      (show U.unmop.obj ⟶ V.unmop.obj from ⟨f.f.unmop,q⟩)), rfl⟩

variable [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- The extended endofunctor has exactly the given crossing on pure tensors. -/
theorem mem_essImage_restrictDual (a : RelativeCenter (A))
    (h : rightExactLinear k M M a.1.unmop) : (T.restrictDual M).essImage a := by
  let d := T.exteriorOfCrossing a.2
  let U : RightExactModuleFunctor E M M k := ⟨d.moduleFunctor h, h⟩
  refine ⟨mop U, ⟨RelativeCenter.isoMk (Iso.refl _) (fun P => ?_)⟩⟩
  rw [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  have eq : ((T.restrictDual M).obj (mop U)).2.β P = a.2.β P := by
    apply Iso.ext
    apply (cancel_mono (a.2.β P).inv).mp
    have i : (((T.restrictDual M).obj (mop U)).2.β P).inv = (a.2.β P).inv := by
      apply Quiver.Hom.unmop_inj
      ext m
      exact d.μ_pure h P m
    rw [Iso.hom_inv_id, ← i, Iso.hom_inv_id]
  exact congrArg Iso.hom eq.symm

end DeligneTensorProduct

namespace DeligneTensorProduct
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
universe v u
variable {k : Type*} [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Linear k C] [Abelian Dᴹᵒᵖ] [Linear k Dᴹᵒᵖ] [Abelian E] [Linear k E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (T : DeligneTensorProduct.{v,u} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {M : Type u} [Category.{v} M] [MonoidalLeftAction E M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    (p : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M)
      (T.tensor.obj ⋙ curriedActionMop E M))

/-- The action of an enveloping Deligne product recovers bimodule
endofunctors by restricting to the two factor actions. -/
def dualToBimodule : DualModuleCategory E M k ⥤ (BimoduleFunctor C D M M)ᴹᵒᵖ :=
  T.restrictDual M ⋙ BimoduleCategory.split p

instance : (T.dualToBimodule p).Monoidal := by unfold dualToBimodule; infer_instance

variable [LinearModuleCategory E M k]

theorem dualToBimodule_isEquivalence [RigidCategory E] [MonoidalPreadditive E]
    [MonoidalLinear k E] (h : ∀ U : BimoduleFunctor C D M M, rightExactLinear k M M U.toFunctor) :
    (T.dualToBimodule p).IsEquivalence := by
  let : (T.restrictDual M).IsEquivalence := {
    faithful := inferInstance
    full := inferInstance
    essSurj := ⟨fun a => T.mem_essImage_restrictDual a (h (BimoduleCategory.splitObj p a))⟩ }
  unfold dualToBimodule
  infer_instance

variable [∀ X : C, (actionLeft M X).Additive] [∀ Y : D, (MonoidalRightAction.actionRight M Y).Additive]

instance : (T.dualToBimodule p).Additive where
  map_add := by intros; rfl

variable [∀ X : C, (actionLeft M X).Linear k] [∀ Y : D, (MonoidalRightAction.actionRight M Y).Linear k]

instance : (T.dualToBimodule p).Linear k where
  map_smul := by intros; rfl

end DeligneTensorProduct
end CatLib
