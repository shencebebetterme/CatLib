/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:19:27 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Finite-dimensional representations of a possibly large algebra

For EGNO 5.2.3, the algebra reconstructed as the natural endomorphisms of
a fiber functor may live in a larger universe than its representation spaces.
We keep the underlying objects in `ModuleCat.{u} k` and the algebra action
explicit. Finiteness refers to dimension over `k`, even for an infinite
dimensional algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory

universe u v

/-- A finite-dimensional left representation of a `k`-algebra. -/
structure FiniteModuleRep (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] where
  /-- The underlying vector space. -/
  V : ModuleCat.{u} k
  /-- A finite-dimensional vector space over the field of scalars. -/
  [finite : FiniteDimensional k V]
  /-- The action is a unital algebra homomorphism. -/
  ρ : A →ₐ[k] Module.End k V

namespace FiniteModuleRep

attribute [instance] finite
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- A linear map between the underlying spaces intertwining the actions. -/
structure Hom (X Y : FiniteModuleRep k A) where
  /-- The underlying morphism of vector spaces. -/
  hom : X.V ⟶ Y.V
  /-- The intertwining condition. -/
  comm (a : A) (x : X.V) : hom.hom (X.ρ a x) = Y.ρ a (hom.hom x)

variable {X Y Z : FiniteModuleRep k A}

theorem Hom.ext {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

instance : Category (FiniteModuleRep k A) where
  Hom := Hom
  id X := ⟨𝟙 X.V, fun _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a x => by
    change g.hom.hom (f.hom.hom _) = _
    rw [f.comm, g.comm]
    rfl⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (X : FiniteModuleRep k A) : (𝟙 X : X ⟶ X).hom = 𝟙 X.V := rfl
@[simp] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- An isomorphism of vector spaces intertwining the actions is an isomorphism of representations. -/
def isoMk (i : X.V ≅ Y.V)
    (h : ∀ (a : A) (x : X.V), i.hom.hom (X.ρ a x) = Y.ρ a (i.hom.hom x)) : X ≅ Y where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun a y => by
    apply i.toLinearEquiv.injective
    change i.toLinearEquiv (i.toLinearEquiv.symm _) = i.hom.hom (X.ρ a _)
    rw [LinearEquiv.apply_symm_apply, h]
    exact congrArg (Y.ρ a) (i.toLinearEquiv.apply_symm_apply y).symm⟩
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

@[simp] theorem isoMk_hom_hom (i : X.V ≅ Y.V) (h) :
    (isoMk (X := X) (Y := Y) i h).hom.hom = i.hom := rfl

@[simp] theorem isoMk_inv_hom (i : X.V ≅ Y.V) (h) :
    (isoMk (X := X) (Y := Y) i h).inv.hom = i.inv := rfl

/-- Forget the algebra action. -/
@[simps] def forget (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] :
    FiniteModuleRep k A ⥤ ModuleCat.{u} k where
  obj X := X.V
  map f := f.hom

instance : (forget k A).Faithful where
  map_injective h := hom_ext h

/-- The vector subspace of intertwiners in the space of all linear maps. -/
def homSubmodule (X Y : FiniteModuleRep k A) : Submodule k (X.V →ₗ[k] Y.V) where
  carrier := {f | ∀ a x, f (X.ρ a x) = Y.ρ a (f x)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' {f g} hf hg a x := by simp [hf a x, hg a x]
  smul_mem' r f hf a x := by simp [hf a x]

/-- Identify representation morphisms with their underlying intertwiners. -/
def homEquiv (X Y : FiniteModuleRep k A) : (X ⟶ Y) ≃ homSubmodule X Y where
  toFun f := ⟨f.hom.hom, f.comm⟩
  invFun f := ⟨ModuleCat.ofHom f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (FiniteModuleRep k A) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : (forget k A).Additive where
  map_add := by intros; rfl

@[simp] theorem zero_hom : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

/-- The scalar action on intertwiners is obtained from the underlying linear maps. -/
@[instance_reducible] def homModule (X Y : FiniteModuleRep k A) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => (homEquiv X Y).symm (r • homEquiv X Y f)⟩
  let F := (forget k A).mapAddHom (X := X) (Y := Y)
  exact Function.Injective.module k F (fun _ _ h => hom_ext h) fun _ _ => rfl

instance : Linear k (FiniteModuleRep k A) where
  homModule := homModule
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

@[simp] theorem smul_hom (r : k) (f : X ⟶ Y) : (r • f).hom = r • f.hom := rfl

instance : (forget k A).Linear k where
  map_smul := by intros; rfl

/-- The identification with the subspace of intertwiners is linear. -/
def homLinearEquiv (X Y : FiniteModuleRep k A) : (X ⟶ Y) ≃ₗ[k] homSubmodule X Y :=
  { homEquiv X Y with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Intertwiners form a finite-dimensional space, regardless of the dimension of the algebra. -/
instance (X Y : FiniteModuleRep k A) : FiniteDimensional k (X ⟶ Y) :=
  (homLinearEquiv X Y).symm.finiteDimensional

end FiniteModuleRep
end CatLib
