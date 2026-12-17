/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:17:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.LinearActionEnd
public import CatLib.TensorCategory.Module.ActionRelativeCenter

/-! # The dual category as a relative center of linear endofunctors

For the action `L(X) = X ⊙ −`, a right-exact linear endofunctor is a
module functor exactly when it carries a relative half-braiding with `L`.
The comparison preserves composition and the underlying transformations.
-/
@[expose] public section
noncomputable section
namespace CatLib.LinearAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] endofunctorMonoidalCategory
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
  [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)] [∀ X : C, (actionLeft M X).Linear k]
local notation "D" => DualModuleCategory C M k
local notation "E" => endofunctors k M
local notation "L" => functor k M C
local notation "J" => ModuleFunctor.toActionCenter C M

/-- The carrier `P` of a module endofunctor, equipped with the crossing
`P(X ⊙ −) ≅ X ⊙ P(−)` supplied by its lineator. -/
def centerObj (P : D) : RelativeCenter L :=
  ⟨⟨mop P.unmop.obj.toFunctor, P.unmop.property⟩, {
    β X := (E).isoMk ((ModuleFunctor.actionCrossing C M P.unmop.obj).β X)
    naturality f := (E).hom_ext ((ModuleFunctor.actionCrossing C M P.unmop.obj).naturality f)
    monoidal X Y := (E).hom_ext ((ModuleFunctor.actionCrossing C M P.unmop.obj).monoidal X Y) }⟩

/-- The comparison `Fun_C(M,M) → Z_L(Rex_k(M,M))` acts on
transformations by retaining their components. -/
def toCenter : D ⥤ RelativeCenter L where
  obj := centerObj k C M
  map f := ⟨ObjectProperty.homMk f.unmop.hom.hom.mop, fun X =>
    (E).hom_ext (((J).map f.unmop.hom.mop).comm X)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toCenter k C M).Faithful where
  map_injective h := Quiver.Hom.unmop_inj ((rightExactModuleFunctor C M M k).hom_ext
    (ModuleFunctor.Hom.ext (congrArg (fun t => t.f.hom.unmop) h)))

instance : (toCenter k C M).Full where
  map_surjective {P Q} f := by
    let a : (J).obj (mop P.unmop.obj) ⟶ (J).obj (mop Q.unmop.obj) :=
      ⟨f.f.hom, fun X => congrArg (fun t => t.hom) (f.comm X)⟩
    exact ⟨(ObjectProperty.homMk (ModuleFunctor.liftActionMap C M a)).mop, rfl⟩

/-- Every relative crossing on a right-exact linear functor recovers its
module lineator, giving `Fun_C(M,M) ≃ Z_L(Rex_k(M,M))`. -/
instance : (toCenter k C M).IsEquivalence where
  essSurj := ⟨fun P => by
    let b : RelativeHalfBraiding (curriedActionMop C M) P.1.obj := {
      β X := (E).ι.mapIso (P.2.β X)
      naturality f := congrArg (fun t => t.hom) (P.2.naturality f)
      monoidal X Y := congrArg (fun t => t.hom) (P.2.monoidal X Y) }
    refine ⟨mop ⟨b.moduleFunctor, P.1.property⟩, ⟨RelativeCenter.isoMk (Iso.refl _) fun X => ?_⟩⟩
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    apply (E).hom_ext
    apply Quiver.Hom.unmop_inj
    ext m
    rfl⟩

instance : (toCenter k C M).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := RelativeCenter.isoMk (Iso.refl _) fun X =>
    (E).hom_ext ((Functor.Monoidal.εIso (J)).hom.comm X)
  μIso P Q := RelativeCenter.isoMk (Iso.refl _) fun X =>
    (E).hom_ext ((Functor.Monoidal.μIso (J) (mop P.unmop.obj) (mop Q.unmop.obj)).hom.comm X)
  μIso_hom_natural_left := fun f Y => RelativeCenter.Hom.ext ((E).hom_ext (congrArg RelativeCenter.Hom.f
    (Functor.LaxMonoidal.μ_natural_left (J) f.unmop.hom.mop (mop Y.unmop.obj))))
  μIso_hom_natural_right := fun X g => RelativeCenter.Hom.ext ((E).hom_ext (congrArg RelativeCenter.Hom.f
    (Functor.LaxMonoidal.μ_natural_right (J) (mop X.unmop.obj) g.unmop.hom.mop)))
  associativity := fun X Y Z => RelativeCenter.Hom.ext ((E).hom_ext (congrArg RelativeCenter.Hom.f
    (Functor.LaxMonoidal.associativity (J) (mop X.unmop.obj) (mop Y.unmop.obj) (mop Z.unmop.obj))))
  left_unitality := fun X => RelativeCenter.Hom.ext ((E).hom_ext (congrArg RelativeCenter.Hom.f
    (Functor.LaxMonoidal.left_unitality (J) (mop X.unmop.obj))))
  right_unitality := fun X => RelativeCenter.Hom.ext ((E).hom_ext (congrArg RelativeCenter.Hom.f
    (Functor.LaxMonoidal.right_unitality (J) (mop X.unmop.obj)))) }

end CatLib.LinearAction
