/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:39:27 +08:00
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Algebra.Opposite

/-! # Finite central bimodules over an algebra (EGNO 2.5.4)

An object consists of a finitely generated left module with a commuting
right action. Using a k-algebra homomorphism from the opposite algebra
makes the two scalar actions agree. For a finite-dimensional algebra,
finite generation on the left is equivalent to finite dimension over k.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory
open scoped ModuleCat
universe u

/-- A k-central A-bimodule, finitely generated on the left. -/
structure FiniteBimodule (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  /-- The underlying left module. -/
  V : FGModuleCat.{u} A
  /-- Right multiplication by elements of A, acting by left module maps. -/
  action : Aᵐᵒᵖ →ₐ[k] End V

namespace FiniteBimodule
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- A morphism of bimodules is a left module map commuting with the right actions. -/
structure Hom (M N : FiniteBimodule k A) where
  hom : M.V ⟶ N.V
  comm (a : Aᵐᵒᵖ) : (M.action a).asHom ≫ hom = hom ≫ (N.action a).asHom

attribute [reassoc] Hom.comm

variable {M N P : FiniteBimodule k A}

theorem Hom.ext {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

instance : Category (FiniteBimodule k A) where
  Hom := Hom
  id M := ⟨𝟙 M.V, fun a => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a => by rw [f.comm_assoc, g.comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

@[ext] theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (M : FiniteBimodule k A) : (𝟙 M : M ⟶ M).hom = 𝟙 M.V := rfl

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
    FiniteBimodule k A ⥤ FGModuleCat.{u} A where
  obj M := M.V
  map f := f.hom

instance : (forget k A).Faithful where
  map_injective h := hom_ext h

end FiniteBimodule
end CatLib
