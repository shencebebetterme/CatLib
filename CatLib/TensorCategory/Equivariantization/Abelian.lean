/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:06:43 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Limits
public import CatLib.CategoryTheory.Abelian.ConservativeFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Abelian and linear structures on the equivariantization

For an action on an additive category, equivariant maps form subgroups of
the underlying Hom groups. If the category is abelian, the forgetful functor
creates finite limits and colimits and reflects isomorphisms, so `Cᴳ` is abelian. For a linear action
these Hom groups are subspaces, and the forgetful functor is linear.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

section Additive
variable [Preadditive C] [HasBinaryProducts C]

instance act_additive (g : G) : (act C g).Additive :=
  (act C g).additive_of_preserves_binary_products

/-- Intertwiners `u g ≫ f = T g f ≫ v g` form an additive subgroup. -/
def homSubgroup (X Y : EquivariantObject G C) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | ∀ g, (X.u g).hom ≫ f = (act C g).map f ≫ (Y.u g).hom}
  zero_mem' := by
    intro g
    rw [Functor.map_zero, comp_zero, zero_comp]
  add_mem' := by
    intro f p hf hp g
    rw [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp, hf g, hp g]
  neg_mem' := by
    intro f hf g
    rw [Preadditive.comp_neg, Functor.map_neg, Preadditive.neg_comp, hf g]

/-- The underlying arrow identifies equivariant maps with the intertwining subgroup. -/
def homEquiv (X Y : EquivariantObject G C) : (X ⟶ Y) ≃ homSubgroup X Y where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.1, f.2⟩

instance : Preadditive (EquivariantObject G C) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : (forget G C).Additive where
  map_add := by intros; rfl

@[simp] theorem zero_hom {X Y : EquivariantObject G C} : (0 : X ⟶ Y).hom = 0 := rfl

@[simp] theorem add_hom {X Y : EquivariantObject G C} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := rfl

end Additive

/-- Kernels and cokernels in `Cᴳ` are computed in `C`. -/
instance abelian [Abelian C] : Abelian (EquivariantObject G C) :=
  CatLib.abelianOfConservativeFunctor (forget G C)

variable [Preadditive C] [HasBinaryProducts C]

instance [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalGroupAction G C] :
    MonoidalPreadditive (EquivariantObject G C) :=
  monoidalPreadditive_of_faithful (forget G C)

variable (k : Type*) [Semiring k] [Linear k C] [∀ g : G, (act C g).Linear k]

/-- A scalar multiple of an intertwiner is again an intertwiner. -/
@[instance_reducible] def homModule (X Y : EquivariantObject G C) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.hom, fun g => by
    rw [Linear.comp_smul, Functor.map_smul, Linear.smul_comp, f.comm]⟩⟩
  let F := (forget G C).mapAddHom (X := X) (Y := Y)
  exact Function.Injective.module k F (fun _ _ h => Hom.ext h) fun _ _ => rfl

instance : Linear k (EquivariantObject G C) where
  homModule := homModule k
  smul_comp _ _ _ r f g := Hom.ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Hom.ext (Linear.comp_smul _ _ _ f.hom r g.hom)

instance : (forget G C).Linear k where
  map_smul := by intros; rfl

@[simp] theorem smul_hom {X Y : EquivariantObject G C} (r : k) (f : X ⟶ Y) :
    (r • f).hom = r • f.hom := rfl

instance [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalGroupAction G C]
    [MonoidalLinear k C] : MonoidalLinear k (EquivariantObject G C) :=
  MonoidalLinear.ofFaithful k (forget G C)

end CatLib.EquivariantObject
