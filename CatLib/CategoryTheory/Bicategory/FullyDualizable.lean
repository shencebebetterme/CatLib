/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Linear.Exact
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.CategoryTheory.Bicategory.Adjunctible
public import CatLib.TwoCategory.Gray.TensorActions
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section
namespace CategoryTheory

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

namespace Bicategory

end Bicategory

namespace Bicategory.TensorActions

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : TensorActions B)

structure DualityData (x y : B) where
  coev : M.tensorUnit ⟶ M.tensorObj x y
  ev : M.tensorObj y x ⟶ M.tensorUnit
  zigzagLeft : eqToHom (M.tensorObj_unit_left x).symm ≫ (M.tensorRight x).obj coev ≫
    eqToHom (M.tensorObj_assoc x y x) ≫ (M.tensorLeft x).obj ev ≫
    eqToHom (M.tensorObj_unit_right x) ≅ 𝟙 x
  zigzagRight : eqToHom (M.tensorObj_unit_right y).symm ≫ (M.tensorLeft y).obj coev ≫
    eqToHom (M.tensorObj_assoc y x y).symm ≫ (M.tensorRight y).obj ev ≫
    eqToHom (M.tensorObj_unit_left y) ≅ 𝟙 y

def IsFullyDualizable (x : B) : Prop :=
  ∃ (y : B) (d : M.DualityData x y), HasAllAdjoints d.coev ∧ HasAllAdjoints d.ev

end Bicategory.TensorActions

abbrev _root_.Algebra.EnvelopingAlgebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A]
    [Algebra R A] : Type v :=
  TensorProduct R A Aᵐᵒᵖ

section Linear

variable (k : Type u) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]

/-- A *Serre functor* of a linear category `C` over a field `k`: an equivalence `S` from `C` to
itself, with linear isomorphisms between the space of morphisms from `X` to `S Y` and the dual of
the space of morphisms from `Y` to `X`, natural in `X` and `Y`.

With the isomorphisms alone, `S` is known as a right Serre functor.

See more: rouquier-2-kac-moody p.14
See more: rouquier-2-kac-moody p.15
See more: standard textbooks
Convention: `S` has an inverse, as in the standard definition; p.14 writes out the isomorphisms alone, and p.15 forms the functor `S₂⁻¹ F S₁`. -/
structure SerreFunctor where
  /-- The functor `S` from `C` to itself. -/
  functor : C ⥤ C
  /-- The functor `S` is an equivalence. -/
  [isEquivalence : functor.IsEquivalence]
  /-- The isomorphism from the morphisms `X ⟶ S Y` to the dual of the morphisms `Y ⟶ X`. -/
  serreIso : ∀ X Y : C, (X ⟶ functor.obj Y) ≃ₗ[k] Module.Dual k (Y ⟶ X)
  /-- The isomorphism is natural in `X` and in `Y`. -/
  naturality : ∀ {X X' Y Y' : C} (f : X' ⟶ X) (g : Y ⟶ Y') (h : X ⟶ functor.obj Y)
    (u : Y' ⟶ X'), serreIso X' Y' (f ≫ h ≫ functor.map g) u = serreIso X Y h (g ≫ u ≫ f)

structure CalabiYauStructure where
  serre : SerreFunctor k C
  trivialization : serre.functor ≅ 𝟭 C

section Deligne

variable (D : Type u₂) [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  (P : Type u₃) [Category.{v₃} P] [Abelian P] [CategoryTheory.Linear k P]

structure DeligneTensorProduct where
  tensor : C ⥤ D ⥤ P
  tensor_left : ∀ X : C, CatLib.IsRightExactLinear k (tensor.obj X)
  tensor_right : ∀ Y : D, CatLib.IsRightExactLinear k (tensor.flip.obj Y)
  essSurj : ∀ (A : Type u₃) [Category.{v₃} A] [Abelian A] [CategoryTheory.Linear k A] (F : C ⥤ D ⥤ A),
    (∀ X, CatLib.IsRightExactLinear k (F.obj X)) → (∀ Y, CatLib.IsRightExactLinear k (F.flip.obj Y)) →
      ∃ G : P ⥤ A, CatLib.IsRightExactLinear k G ∧
        Nonempty (tensor ⋙ (Functor.whiskeringRight D P A).obj G ≅ F)
  fullyFaithful : ∀ (A : Type u₃) [Category.{v₃} A] [Abelian A] [CategoryTheory.Linear k A]
    (G G' : P ⥤ A), CatLib.IsRightExactLinear k G → CatLib.IsRightExactLinear k G' →
      Function.Bijective (fun η : G ⟶ G' =>
        Functor.whiskerLeft tensor ((Functor.whiskeringRight D P A).map η))

end Deligne

open MonoidalCategory in
structure EnvelopingCategory (T : Type u₁) [Category.{v₁} T] [Preadditive T] [CategoryTheory.Linear k T]
    [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
    (P : Type u₃) [Category.{v₃} P] [Abelian P] [CategoryTheory.Linear k P] [MonoidalCategory P]
    [MonoidalPreadditive P] [MonoidalLinear k P] extends DeligneTensorProduct k T T P where
  tensorMonoidal :
    (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj tensor).Monoidal
  tensorLeft_rightExact : ∀ X : P, CatLib.IsRightExactLinear k (MonoidalCategory.tensorLeft X)
  tensorRight_rightExact : ∀ X : P, CatLib.IsRightExactLinear k (MonoidalCategory.tensorRight X)

end Linear

end CategoryTheory
