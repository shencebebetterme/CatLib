/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:20:29 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-! # Copowers by arbitrary modules

For a linear category, tensoring an object `X` by a module `V` represents
the functor of linear maps `V →ₗ[k] (X ⟶ -)`. The injections are indexed
by the elements of the module.
-/

@[expose] public section
noncomputable section
namespace CatLib.Copower
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
  {V W Z : ModuleCat.{u} k} {X Y Y' : C}

/-- A linear family with the universal property of the copower. -/
def Universal (ι : V →ₗ[k] (X ⟶ Y)) : Prop :=
  ∀ ⦃B : C⦄ (b : V →ₗ[k] (X ⟶ B)), ∃! f : Y ⟶ B, ∀ v, ι v ≫ f = b v

namespace Universal
variable {ι : V →ₗ[k] (X ⟶ Y)} (h : Universal ι)

/-- The map `Y ⟶ B` corresponding to a linear family `b`. -/
def desc (b : V →ₗ[k] (X ⟶ Y')) : Y ⟶ Y' := (h b).choose

@[reassoc, simp]
theorem fac (b : V →ₗ[k] (X ⟶ Y')) (v : V) : ι v ≫ h.desc b = b v := (h b).choose_spec.1 v

include h in
theorem hom_ext {f g : Y ⟶ Y'} (e : ∀ v, ι v ≫ f = ι v ≫ g) : f = g :=
  (h ((Linear.rightComp k _ g).comp ι)).unique e (fun _ => rfl)

/-- The representing equivalence, in linear form. -/
def homEquiv : (Y ⟶ Y') ≃ₗ[k] (V →ₗ[k] (X ⟶ Y')) where
  toFun f := (Linear.rightComp k _ f).comp ι
  invFun := h.desc
  left_inv f := h.hom_ext (fun v => h.fac _ v)
  right_inv b := LinearMap.ext (h.fac b)
  map_add' f g := LinearMap.ext (fun v => by simp [Preadditive.comp_add])
  map_smul' r f := LinearMap.ext (fun v => by simp)

end Universal

/-- Choices of copowers for all modules and all objects. -/
structure System (k : Type u) [CommRing k] (C : Type v) [Category.{u} C]
    [Preadditive C] [Linear k C] where
  obj : ModuleCat.{u} k → C → C
  ι (V : ModuleCat.{u} k) (X : C) : V →ₗ[k] (X ⟶ obj V X)
  universal (V : ModuleCat.{u} k) (X : C) : Universal (ι V X)

end CatLib.Copower
