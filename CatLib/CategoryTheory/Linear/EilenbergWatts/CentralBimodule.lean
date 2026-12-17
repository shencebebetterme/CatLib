/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 00:02:05 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Central bimodules over an algebra

The algebra map `Aᵐᵒᵖ →ₐ[k] End V` gives a right action on a left module
`V`. Intertwiners form a `k`-linear category with a faithful linear
forgetful functor to left modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory
open scoped ModuleCat
universe u

/-- A k-central A-bimodule, with arbitrary underlying left module. -/
structure CentralBimodule (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  /-- The underlying left module. -/
  V : ModuleCat.{u} A
  /-- Right multiplication by elements of A, acting by left module maps. -/
  action : Aᵐᵒᵖ →ₐ[k] End V

namespace CentralBimodule
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- A morphism of bimodules is a left module map commuting with the right actions. -/
structure Hom (M N : CentralBimodule k A) where
  hom : M.V ⟶ N.V
  comm (a : Aᵐᵒᵖ) : (M.action a).asHom ≫ hom = hom ≫ (N.action a).asHom

attribute [reassoc] Hom.comm

variable {M N P : CentralBimodule k A}

theorem Hom.ext {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

instance : Category (CentralBimodule k A) where
  Hom := Hom
  id M := ⟨𝟙 M.V, fun a => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a => by rw [f.comm_assoc, g.comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

@[ext] theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (M : CentralBimodule k A) : (𝟙 M : M ⟶ M).hom = 𝟙 M.V := rfl

@[simp] theorem comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- A left module isomorphism commuting with the right actions is a bimodule isomorphism. -/
def isoMk (i : M.V ≅ N.V)
    (h : ∀ a : Aᵐᵒᵖ, (M.action a).asHom ≫ i.hom = i.hom ≫ (N.action a).asHom) :
    M ≅ N where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun a => by
    apply (cancel_mono i.hom).mp
    rw [Category.assoc, Category.assoc, h, i.inv_hom_id_assoc, i.inv_hom_id, Category.comp_id]⟩
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

@[simp] theorem isoMk_hom_hom (i : M.V ≅ N.V) (h) :
    (isoMk (M := M) (N := N) i h).hom.hom = i.hom := rfl

@[simp] theorem isoMk_inv_hom (i : M.V ≅ N.V) (h) :
    (isoMk (M := M) (N := N) i h).inv.hom = i.inv := rfl

/-- Forget the right action. -/
def forget (k A : Type u) [Field k] [Ring A] [Algebra k A] :
    CentralBimodule k A ⥤ ModuleCat.{u} A where
  obj M := M.V
  map f := f.hom

instance : (forget k A).Faithful where
  map_injective h := hom_ext h

/-- The space of left module maps which also commute with the right actions. -/
def homSubmodule (M N : CentralBimodule k A) : Submodule k (M.V ⟶ N.V) where
  carrier := {f | ∀ a, (M.action a).asHom ≫ f = f ≫ (N.action a).asHom}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro f g hf hg a
    rw [Preadditive.comp_add, Preadditive.add_comp, hf a, hg a]
  smul_mem' := by
    intro r f hf a
    rw [Linear.comp_smul, Linear.smul_comp, hf a]

/-- A bimodule map is precisely a vector in the intertwiner subspace. -/
def homEquiv (M N : CentralBimodule k A) : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.val, f.property⟩

instance preadditive : Preadditive (CentralBimodule k A) where
  homGroup M N := (homEquiv M N).addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance linear : Linear k (CentralBimodule k A) where
  homModule M N :=
    let e : (M ⟶ N) ≃+ homSubmodule M N := { homEquiv M N with map_add' := fun _ _ => rfl }
    e.module k
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

variable {M N : CentralBimodule k A}

@[simp] theorem zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem smul_hom (r : k) (f : M ⟶ N) : (r • f).hom = r • f.hom := rfl

instance forget_additive : (forget k A).Additive where map_add := rfl

instance forget_linear : (forget k A).Linear k where map_smul _ _ := rfl

end CentralBimodule

end CatLib.ModuleEilenbergWatts
