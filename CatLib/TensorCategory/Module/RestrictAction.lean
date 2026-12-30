/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:02:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Restriction of a module action along a tensor functor

The restricted action sends (X,m) to e(X) ⊙ m. Its constraints use the
oplax monoidal comparisons of e, followed by the given action constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] {M N : Type*} [Category* M] [Category* N]
    [MonoidalLeftAction B M] [MonoidalLeftAction B N]

variable (M) in
/-- Pull back the given action of B along a monoidal functor A → B. -/
@[instance_reducible] def action : MonoidalLeftAction A M :=
  actionOfMonoidalFunctorToEndofunctorMop (e ⋙ curriedActionMop B M)

theorem assoc_hom (X Y : A) (m : M) :
    letI := action e M
    (αₗ X Y m).hom = δ e X Y ⊵ₗ m ≫ (αₗ (e.obj X) (e.obj Y) m).hom := by
  rfl

theorem unit_hom (m : M) :
    letI := action e M
    (λₗ[A] m).hom = η e ⊵ₗ m ≫ (λₗ[B] m).hom := by
  rfl

/-- Restriction leaves the underlying functor unchanged. -/
def restrict (F : ModuleFunctor B M N) :
    letI := action e M
    letI := action e N
    ModuleFunctor A M N := by
  letI := action e M
  letI := action e N
  let L := F.toFunctor
  letI : L.LaxLeftLinear A := {
    μₗ X m := μₗ L (e.obj X) m
    μₗ_naturality_left {_ _} f m := μₗ_naturality_left L (e.map f) m
    μₗ_naturality_right X {_ _} f := μₗ_naturality_right L (e.obj X) f
    μₗ_associativity X Y m := by
      change μₗ L (e.obj (X ⊗ Y)) m ≫ L.map (δ e X Y ⊵ₗ m ≫
        (αₗ (e.obj X) (e.obj Y) m).hom) =
        (δ e X Y ⊵ₗ L.obj m ≫ (αₗ (e.obj X) (e.obj Y) (L.obj m)).hom) ≫
          e.obj X ⊴ₗ μₗ L (e.obj Y) m ≫ μₗ L (e.obj X) (e.obj Y ⊙ₗ m)
      rw [L.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]
    μₗ_unitality m := by
      change η e ⊵ₗ L.obj m ≫ (λₗ[B] (L.obj m)).hom =
        μₗ L (e.obj (𝟙_ A)) m ≫ L.map (η e ⊵ₗ m ≫ (λₗ[B] m).hom)
      rw [L.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality] }
  letI (X : A) (m : M) : IsIso (μₗ L X m) :=
    inferInstanceAs (IsIso (μₗ F.toFunctor (e.obj X) m))
  exact { toFunctor := L, linear := ModuleInternalHom.leftLinearOfIsIso L }

variable (M N) in
/-- On transformations, restriction simply forgets some of the equivariance conditions. -/
def restriction :
    letI := action e M
    letI := action e N
    ModuleFunctor B M N ⥤ ModuleFunctor A M N := by
  letI := action e M
  letI := action e N
  exact {
    obj := restrict e
    map f := ⟨f.hom, fun X m => f.comm (e.obj X) m⟩ }

section
variable (k : Type*) [Field k] [Abelian A] [Abelian B] [Linear k A] [Linear k B]
    [Abelian M] [Linear k M] [LinearModuleCategory B M k]

/-- Exactness in the acting argument is preserved under restriction along
any exact linear monoidal functor. No faithfulness is needed. -/
theorem linearOfExact [e.Linear k] [PreservesFiniteLimits e] [PreservesFiniteColimits e] :
    letI := action e M
    LinearModuleCategory A M k := by
  let := action e M
  exact {
    additive_left X := inferInstanceAs (actionLeft M (e.obj X)).Additive
    linear_left X := inferInstanceAs ((actionLeft M (e.obj X)).Linear k)
    linear_right m := inferInstanceAs ((e ⋙ actionRight B m).Linear k)
    leftExact_right m := inferInstanceAs (PreservesFiniteLimits (e ⋙ actionRight B m))
    rightExact_right m := inferInstanceAs (PreservesFiniteColimits (e ⋙ actionRight B m)) }

/-- A linear monoidal equivalence preserves the linear module axioms under restriction. -/
theorem linear [e.IsEquivalence] [e.Linear k] [e.Additive] :
    letI := action e M
    LinearModuleCategory A M k :=
  linearOfExact e k

end

variable [e.IsEquivalence]

/-- Equivalences preserve projective objects in the acting category. -/
theorem exact (h : IsExactModuleAction B M) :
    letI := action e M
    IsExactModuleAction A M :=
  fun P hp m => h (e.obj P) ((e.asEquivalence.map_projective_iff P).mpr hp) m

end CatLib.RestrictAction
