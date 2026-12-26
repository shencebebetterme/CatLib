/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Linear functors between categories of modules over finite-dimensional algebras are
bimodule functors for the actions of vector spaces.
-/
public import CatLib.CategoryTheory.Abelian.FiniteModules.TensorBalanced
public import CatLib.TensorCategory.BimoduleFunctor
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

@[expose] public section
/-! # Linear functors are bimodule functors over vector spaces -/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace CatLib.FiniteModules

open CatLib.TensorCategory

section OfLineator

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M N : Type*} [Category M] [Category N]

/-- A functor commutes with left actions as soon as it carries isomorphisms
`c ⊙ₗ F m ≅ F (c ⊙ₗ m)` that are natural in both variables and compatible with the
associators and the unitors of the two actions. -/
@[reducible]
def leftLinearOfLineator [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    (e : ∀ (c : C) (m : M), c ⊙ₗ F.obj m ≅ F.obj (c ⊙ₗ m))
    (naturality_left : ∀ {c c' : C} (f : c ⟶ c') (m : M),
      f ⊵ₗ F.obj m ≫ (e c' m).hom = (e c m).hom ≫ F.map (f ⊵ₗ m))
    (naturality_right : ∀ (c : C) {m m' : M} (f : m ⟶ m'),
      c ⊴ₗ F.map f ≫ (e c m').hom = (e c m).hom ≫ F.map (c ⊴ₗ f))
    (associativity : ∀ (c c' : C) (m : M),
      (e (c ⊗ c') m).hom ≫ F.map (αₗ c c' m).hom =
        (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (e c' m).hom ≫ (e c (c' ⊙ₗ m)).hom)
    (unitality : ∀ m : M, (λₗ (F.obj m)).hom = (e (𝟙_ C) m).hom ≫ F.map (λₗ m).hom) :
    F.LeftLinear C where
  μₗ c m := (e c m).hom
  δₗ c m := (e c m).inv
  μₗ_naturality_left := naturality_left
  μₗ_naturality_right := naturality_right
  μₗ_associativity := associativity
  μₗ_unitality := unitality
  δₗ_naturality_left := by
    intro c c' f m
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δₗ_naturality_right := by
    intro c m m' f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δₗ_associativity := by
    intro c c' m
    rw [Iso.inv_comp_eq, reassoc_of% associativity c c' m, Iso.hom_inv_id_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv := by
    intro m
    apply Iso.inv_ext
    rw [unitality m, Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
      Category.id_comp, Iso.hom_inv_id]
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- A functor commutes with right actions as soon as it carries isomorphisms
`F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` that are natural in both variables and compatible with the
associators and the unitors of the two actions. -/
@[reducible]
def rightLinearOfLineator [MonoidalRightAction C M] [MonoidalRightAction C N] (F : M ⥤ N)
    (e : ∀ (m : M) (c : C), F.obj m ⊙ᵣ c ≅ F.obj (m ⊙ᵣ c))
    (naturality_right : ∀ (m : M) {c c' : C} (f : c ⟶ c'),
      F.obj m ⊴ᵣ f ≫ (e m c').hom = (e m c).hom ≫ F.map (m ⊴ᵣ f))
    (naturality_left : ∀ {m m' : M} (f : m ⟶ m') (c : C),
      F.map f ⊵ᵣ c ≫ (e m' c).hom = (e m c).hom ≫ F.map (f ⊵ᵣ c))
    (associativity : ∀ (m : M) (c c' : C),
      (e m (c ⊗ c')).hom ≫ F.map (αᵣ m c c').hom =
        (αᵣ (F.obj m) c c').hom ≫ (e m c).hom ⊵ᵣ c' ≫ (e (m ⊙ᵣ c) c').hom)
    (unitality : ∀ m : M, (ρᵣ (F.obj m)).hom = (e m (𝟙_ C)).hom ≫ F.map (ρᵣ m).hom) :
    F.RightLinear C where
  μᵣ m c := (e m c).hom
  δᵣ m c := (e m c).inv
  μᵣ_naturality_right := naturality_right
  μᵣ_naturality_left := naturality_left
  μᵣ_associativity := associativity
  μᵣ_unitality := unitality
  δᵣ_naturality_right := by
    intro m c c' f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δᵣ_naturality_left := by
    intro m m' f c
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δᵣ_associativity := by
    intro m c c'
    rw [Iso.inv_comp_eq, reassoc_of% associativity m c c', Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  δᵣ_unitality_inv := by
    intro m
    apply Iso.inv_ext
    rw [unitality m, Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
      Category.id_comp, Iso.hom_inv_id]
  μᵣ_comp_δᵣ := by intros; simp
  δᵣ_comp_μᵣ := by intros; simp

end OfLineator

section Middle

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]

end Middle

section Incl

open ModuleCat

variable (k : Type w) [Field k] {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]

end Incl

section Lineator

open ModuleCat

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
variable [Ring B] [Algebra k B] [Module.Finite k B]
variable (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B) [F.Additive] [F.Linear k]

end Lineator

section Bimodule

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
variable [Ring B] [Algebra k B] [Module.Finite k B]
variable (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B) [F.Additive] [F.Linear k]

attribute [local instance] vectRightAction vectLeftAction vectBimoduleCategory

end Bimodule

section BimoduleFunctor

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
variable [Ring B] [Algebra k B] [Module.Finite k B]

attribute [local instance] vectRightAction vectLeftAction vectBimoduleCategory

end BimoduleFunctor

section ActFunctor

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance 10] vectRightAction vectLeftAction vectBimoduleCategory

end ActFunctor

section Regular

open ModuleCat

variable (k : Type w) [Field k]

end Regular

section ToRegular

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance 10] vectRightAction vectLeftAction vectBimoduleCategory

end ToRegular

end CatLib.FiniteModules
