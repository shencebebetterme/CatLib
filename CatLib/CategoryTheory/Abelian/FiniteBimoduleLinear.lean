/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:42:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Linear structure on finite bimodules (EGNO 2.5.4)

The maps commuting with a right action form a linear subspace of the
left-module maps. This makes evaluation at the regular module linear.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory
open scoped ModuleCat

universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace FiniteBimodule

/-- The space of left module maps which also commute with the right actions. -/
def homSubmodule (M N : FiniteBimodule k A) : Submodule k (M.V ⟶ N.V) where
  carrier := {f | ∀ a, (M.action a).asHom ≫ f = f ≫ (N.action a).asHom}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro f g hf hg a
    rw [Preadditive.comp_add, Preadditive.add_comp, hf a, hg a]
  smul_mem' := by
    intro r f hf a
    rw [Linear.comp_smul, Linear.smul_comp, hf a]

/-- A bimodule map is precisely a vector in the intertwiner subspace. -/
def homEquiv (M N : FiniteBimodule k A) : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.hom, f.comm⟩
  invFun f := ⟨f.val, f.property⟩

instance preadditive : Preadditive (FiniteBimodule k A) where
  homGroup M N := (homEquiv M N).addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance linear : Linear k (FiniteBimodule k A) where
  homModule M N :=
    let e : (M ⟶ N) ≃+ homSubmodule M N := { homEquiv M N with map_add' := fun _ _ => rfl }
    e.module k
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

variable {M N : FiniteBimodule k A}

@[simp] theorem zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem smul_hom (r : k) (f : M ⟶ N) : (r • f).hom = r • f.hom := rfl

instance forget_additive : (forget k A).Additive where map_add := rfl

instance forget_linear : (forget k A).Linear k where map_smul _ _ := rfl

/-- For a finite-dimensional algebra, bimodule morphism spaces are finite dimensional. -/
instance hom_finite [FiniteDimensional k A] (M N : FiniteBimodule k A) :
    FiniteDimensional k (M ⟶ N) := by
  have : FiniteDimensional k ((forget k A).obj M ⟶ (forget k A).obj N) :=
    FiniteEilenbergWatts.hom_finite k M.V N.V
  exact FiniteDimensional.of_injective ((forget k A).mapLinearMap k)
    ((forget k A).map_injective (X := M) (Y := N))

end FiniteBimodule

namespace FiniteEilenbergWatts
variable (k A) [IsNoetherianRing A]

instance evaluation_additive : (evaluation k A).Additive where
  map_add := rfl

instance evaluation_linear : (evaluation k A).Linear k where
  map_smul _ _ := rfl

end FiniteEilenbergWatts

end CatLib
