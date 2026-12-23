/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:49:25 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Bimodules between two different algebras

The left algebra A and right algebra B need not coincide. This is the
two-algebra version of the linear category of central bimodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory
open scoped ModuleCat
universe u

/-- A k-central (A,B)-bimodule with arbitrary underlying left module. -/
structure Mixed (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] where
  /-- The underlying left module. -/
  V : ModuleCat.{u} A
  /-- Right multiplication by elements of B, acting by left module maps. -/
  action : Bᵐᵒᵖ →ₐ[k] End V

namespace Mixed
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- A morphism of bimodules is a left module map commuting with the right actions. -/
structure Hom (M N : Mixed k A B) where
  hom : M.V ⟶ N.V
  comm (a : Bᵐᵒᵖ) : (M.action a).asHom ≫ hom = hom ≫ (N.action a).asHom

attribute [reassoc] Hom.comm

variable {M N P : Mixed k A B}

theorem Hom.ext {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

instance : Category (Mixed k A B) where
  Hom := Hom
  id M := ⟨𝟙 M.V, fun a => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a => by rw [f.comm_assoc, g.comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

@[ext] theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (M : Mixed k A B) : (𝟙 M : M ⟶ M).hom = 𝟙 M.V := rfl

@[simp] theorem comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Forget the right action. -/
def forget (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    Mixed k A B ⥤ ModuleCat.{u} A where
  obj M := M.V
  map f := f.hom

instance : (forget k A B).Faithful where
  map_injective h := hom_ext h

/-- The space of left module maps which also commute with the right actions. -/
def homSubmodule (M N : Mixed k A B) : Submodule k (M.V ⟶ N.V) where
  carrier := {f | ∀ a, (M.action a).asHom ≫ f = f ≫ (N.action a).asHom}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro f g hf hg a
    rw [Preadditive.comp_add, Preadditive.add_comp, hf a, hg a]
  smul_mem' := by
    intro r f hf a
    rw [Linear.comp_smul, Linear.smul_comp, hf a]

/-- A bimodule map is precisely a vector in the intertwiner subspace. -/
def homEquiv (M N : Mixed k A B) : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.val, f.property⟩

instance preadditive : Preadditive (Mixed k A B) where
  homGroup M N := (homEquiv M N).addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance linear : Linear k (Mixed k A B) where
  homModule M N :=
    let e : (M ⟶ N) ≃+ homSubmodule M N := { homEquiv M N with map_add' := fun _ _ => rfl }
    e.module k
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

variable {M N : Mixed k A B}

@[simp] theorem zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem smul_hom (r : k) (f : M ⟶ N) : (r • f).hom = r • f.hom := rfl

instance forget_additive : (forget k A B).Additive where map_add := rfl

instance forget_linear : (forget k A B).Linear k where map_smul _ _ := rfl

end Mixed

end CatLib.ModuleEilenbergWatts
