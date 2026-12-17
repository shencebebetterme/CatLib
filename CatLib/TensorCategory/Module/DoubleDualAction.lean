/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:59:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualLinear
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # The canonical action on the double dual

The dual acts on the original module category by evaluation `(F,m) ↦ F(m)`.
For this action, each left translation `m ↦ X ⊙ m` is equivariant, with
comparison `F(X ⊙ m) ≅ X ⊙ F(m)`. These are the components of the canonical
comparison with the double dual of EGNO, §7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
local notation "D" => DualModuleCategory C M k

/-- Forget the linearity and lineator of an endofunctor. The target uses
the same composition law `(F ⊗ G)(m) = F(G(m))` as the dual. -/
def toEnd : D ⥤ (M ⥤ M)ᴹᵒᵖ where
  obj F := mop F.unmop.obj.toFunctor
  map f := f.unmop.hom.hom.mop

instance : (toEnd k C M).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := by intro X Y f Z; simp; rfl
  μIso_hom_natural_right := by intro X Y Z f; simp; rfl
  associativity := by intro F G H; simp; rfl
  left_unitality := by intro F; simp; rfl
  right_unitality := by intro F; simp; rfl }

/-- Evaluation of module endofunctors gives the action `F ⊙ m = F(m)` of the dual. -/
instance evaluationAction : MonoidalLeftAction D M :=
  actionOfMonoidalFunctorToEndofunctorMop (toEnd k C M)

attribute [local instance] Abelian.hasFiniteBiproducts
instance (F : D) : (actionLeft M F).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ F.unmop.obj.toFunctor F.unmop.property.1

instance (F : D) : (actionLeft M F).Linear k := F.unmop.property.2

variable {C M}

/-- Each translation `m ↦ X ⊙ m` commutes with evaluation by a module functor
`F`. Its comparison is the inverse of the original lineator of `F`. -/
def translation (X : C) : ModuleFunctor D M M where
  toFunctor := actionLeft M X
  linear := by
    let L := actionLeft M X
    letI : L.LaxLeftLinear D := {
      μₗ F m := δₗ F.unmop.obj.toFunctor X m
      μₗ_naturality_left := by
        intro F G f m
        change f.unmop.hom.hom.app _ ≫ δₗ G.unmop.obj.toFunctor X m =
          δₗ F.unmop.obj.toFunctor X m ≫ X ⊴ₗ f.unmop.hom.hom.app m
        apply (cancel_epi (μₗ F.unmop.obj.toFunctor X m)).mp
        rw [μₗ_comp_δₗ_assoc, ← Category.assoc, f.unmop.hom.comm, Category.assoc,
          μₗ_comp_δₗ, Category.comp_id]
      μₗ_naturality_right := by
        intro F m n f
        exact δₗ_naturality_right F.unmop.obj.toFunctor X f
      μₗ_associativity := by
        intro F G m
        change (_ ≫ _) ≫ X ⊴ₗ 𝟙 _ = 𝟙 _ ≫ _ ≫ _
        simp [toEnd]
      μₗ_unitality := by intro m; change 𝟙 _ = 𝟙 _ ≫ X ⊴ₗ 𝟙 _; simp }
    letI (F : D) (m : M) : IsIso (μₗ L F m) :=
      inferInstanceAs (IsIso (δₗ F.unmop.obj.toFunctor X m))
    exact ModuleInternalHom.leftLinearOfIsIso L

variable [∀ X : C, (actionLeft M X).Linear k] [RigidCategory C]
variable (C M)

/-- The canonical functor `C → (C*_M)*_M` sends `X` to its action on `M` and
a map `f` to the transformation with components `f ⊙ id_m`. -/
def doubleDualAction : C ⥤ DualModuleCategory D M k where
  obj X := mop ⟨translation k X, ⟨(actionLeft_exact X).2, inferInstanceAs ((actionLeft M X).Linear k)⟩⟩
  map {X Y} f := (ObjectProperty.homMk (show translation (M := M) k X ⟶ translation k Y from {
    hom := (curriedAction C M).map f
    comm := fun F m => (δₗ_naturality_left F.unmop.obj.toFunctor f m).symm })).mop
  map_id X := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (curriedAction C M).map_id X
  map_comp f g := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (curriedAction C M).map_comp f g

/-- The unit of the double-dual comparison has components `m → 𝟙 ⊙ m`. -/
def doubleDualUnitIso : 𝟙_ (DualModuleCategory D M k) ≅ (doubleDualAction k C M).obj (𝟙_ C) := by
  let e := (actionUnitNatIso C M).symm
  have h : IsModuleNatTrans D (F := (ModuleFunctor.id D M).toFunctor)
      (G := (translation (M := M) k (𝟙_ C)).toFunctor) e.hom := by
    intro P m
    change 𝟙 _ ≫ (λₗ[C] _).inv = P.unmop.obj.toFunctor.map (λₗ[C] m).inv ≫ δₗ _ _ _
    rw [Category.id_comp]
    exact δₗ_unitality_inv P.unmop.obj.toFunctor m
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := ModuleFunctor.id D M)
    (G := translation k (𝟙_ C)) e h (IsModuleNatTrans.inv (C := D) (F := (ModuleFunctor.id D M).toFunctor)
      (G := (translation k (𝟙_ C)).toFunctor) e h))).mop

/-- The tensorator is the inverse action associator
`X ⊙ (Y ⊙ m) ≅ (X ⊗ Y) ⊙ m`, as a transformation of dual-module functors. -/
def doubleDualTensorIso (X Y : C) : (doubleDualAction k C M).obj X ⊗ (doubleDualAction k C M).obj Y ≅
    (doubleDualAction k C M).obj (X ⊗ Y) := by
  let e := (Functor.Monoidal.μIso (curriedActionMop C M) X Y).unmop
  have h : IsModuleNatTrans D (F := ((translation (M := M) k Y).comp (translation k X)).toFunctor)
      (G := (translation k (X ⊗ Y)).toFunctor) e.hom := by
    intro P m
    exact (Category.assoc _ _ _).trans (δₗ_associativity_inv P.unmop.obj.toFunctor X Y m)
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := (translation k Y).comp (translation k X))
    (G := translation k (X ⊗ Y)) e h (IsModuleNatTrans.inv (C := D)
      (F := ((translation k Y).comp (translation k X)).toFunctor)
      (G := (translation k (X ⊗ Y)).toFunctor) e h))).mop

instance : (doubleDualAction k C M).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := doubleDualUnitIso k C M
  μIso := doubleDualTensorIso k C M
  μIso_hom_natural_left := by
    intro X Y f Z
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.μ_natural_left (curriedActionMop C M) f Z)
  μIso_hom_natural_right := by
    intro X Y Z f
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.μ_natural_right (curriedActionMop C M) Z f)
  associativity := by
    intro X Y Z
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.associativity (curriedActionMop C M) X Y Z)
  left_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.left_unitality (curriedActionMop C M) X)
  right_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.right_unitality (curriedActionMop C M) X) }

variable [Preadditive C] [Linear k C]

instance [∀ m : M, (actionRight C m).Linear k] : (doubleDualAction k C M).Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_smul r f

instance [∀ m : M, (actionRight C m).Additive] : (doubleDualAction k C M).Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_add (f := f) (g := g)

end CatLib.DualModuleCategory
