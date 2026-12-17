/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:32:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SuperFrameTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra

/-! # The functor of reduced homogeneous coordinates

We keep a frame for each object, while allowing arbitrary morphisms
between their images. In particular, splittings constructed after
extending scalars can be evaluated even when the original functor is
not full.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open OddLine
open scoped TensorProduct

/-- Simultaneous trivializations and a specialization of the scalars. -/
structure SuperFrame.Reduction (k : Type*) [Field k] {A C : Type*} [Category* A]
    [Category* C] [MonoidalCategory C] [Preadditive C] [SymmetricCategory C]
    [Linear k C] (F : A ⥤ C) (K : Type*) [Field K] [Algebra k K] where
  L : C
  u : OddLine L
  t : UnitCharacter k C K
  P : ∀ X, SuperFrame L (F.obj X)

namespace SuperFrame.Reduction
variable {k : Type*} [Field k] {K : Type w} [Field K] [Algebra k K]
    {A C : Type*} [Category* A] [Category* C]
    [MonoidalCategory C] [Preadditive C] [SymmetricCategory C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {F : A ⥤ C}
    (D : SuperFrame.Reduction k F K) {X Y Z : A} {a b c : Bool}

/-- The vector space with the specified homogeneous basis. -/
def space (X : A) := ModuleCat.of K ((D.P X).ι → K)

/-- Action on all morphisms of the splitting category between these objects. -/
def act (f : F.obj X ⟶ F.obj Y) : D.space X ⟶ D.space Y :=
  ModuleCat.ofHom ((D.P X).map D.u D.t (D.P Y) f)

variable [CharZero k]

@[simp] theorem act_id (X : A) : D.act (𝟙 (F.obj X)) = 𝟙 (D.space X) :=
  ModuleCat.hom_ext ((D.P X).map_id D.u D.t)

theorem act_comp (f : F.obj X ⟶ F.obj Y) (g : F.obj Y ⟶ F.obj Z) :
    D.act (f ≫ g) = D.act f ≫ D.act g :=
  ModuleCat.hom_ext ((D.P X).map_comp D.u D.t (D.P Y) (D.P Z) f g)

theorem act_add (f g : F.obj X ⟶ F.obj Y) :
    D.act (f + g) = D.act f + D.act g :=
  ModuleCat.hom_ext ((D.P X).map_add D.u D.t (D.P Y) f g)

/-- The specialized functor to finite-dimensional vector spaces. -/
def functor : A ⥤ ModuleCat.{w} K where
  obj := D.space
  map f := D.act (F.map f)
  map_id X := by rw [F.map_id,D.act_id]
  map_comp f g := by rw [F.map_comp,D.act_comp]

theorem finite (X : A) : FiniteDimensional K (D.functor.obj X) :=
  inferInstanceAs (FiniteDimensional K ((D.P X).ι → K))

instance [Preadditive A] [F.Additive] : D.functor.Additive where
  map_add := by intros; simp only [functor,F.map_add,D.act_add]

instance [Preadditive A] [Linear k A] [F.Additive] [F.Linear k] : D.functor.Linear k where
  map_smul {X Y} f r := by
    change D.act (F.map _) = r • D.act (F.map f)
    rw [F.map_smul]
    have h := (D.P X).map_smul D.u D.t (D.P Y) r (F.map f)
    rw [← IsScalarTower.algebraMap_smul K r ((D.P X).map D.u D.t (D.P Y) (F.map f))] at h
    exact ModuleCat.hom_ext h

/-- A homogeneous vector coming from a morphism of lines. -/
def vector (x : line D.L a ⟶ F.obj X) : D.functor.obj X :=
  (D.P X).coords D.u D.t x

@[simp] theorem vector_neg (x : line D.L a ⟶ F.obj X) :
    D.vector (-x) = -D.vector x := (D.P X).coords_neg D.u D.t x

@[simp] theorem vector_cast (h : a = b) (x : line D.L b ⟶ F.obj X) :
    D.vector (eqToHom (congrArg (line D.L) h) ≫ x) = D.vector x :=
  (D.P X).coords_cast D.u D.t h x

theorem map_vector (f : X ⟶ Y) (x : line D.L a ⟶ F.obj X) :
    D.functor.map f (D.vector x) = D.vector (x ≫ F.map f) :=
  (D.P X).map_coords D.u D.t (D.P Y) (F.map f) x

theorem ext_vector {M : ModuleCat.{w} K} {f g : D.functor.obj X ⟶ M}
    (h : ∀ (a : Bool) (x : line D.L a ⟶ F.obj X), f (D.vector x) = g (D.vector x)) :
    f = g := by
  apply ModuleCat.hom_ext
  apply (D.P X).linear_ext D.u D.t
  exact fun j => h _ ((D.P X).i j)

theorem ext_tensor {M : ModuleCat.{w} K} {f g : D.functor.obj X ⊗ D.functor.obj Y ⟶ M}
    (h : ∀ (a b : Bool) (x : line D.L a ⟶ F.obj X) (y : line D.L b ⟶ F.obj Y),
      f (D.vector x ⊗ₜ[K] D.vector y) = g (D.vector x ⊗ₜ[K] D.vector y)) : f = g := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply (D.P X).linear_ext D.u D.t
  intro i
  apply (D.P Y).linear_ext D.u D.t
  exact fun j => h _ _ ((D.P X).i i) ((D.P Y).i j)

theorem ext_triple {M : ModuleCat.{w} K}
    {f g : (D.functor.obj X ⊗ D.functor.obj Y) ⊗ D.functor.obj Z ⟶ M}
    (h : ∀ (a b c : Bool) (x : line D.L a ⟶ F.obj X) (y : line D.L b ⟶ F.obj Y)
      (z : line D.L c ⟶ F.obj Z),
      f (D.vector x ⊗ₜ[K] D.vector y ⊗ₜ[K] D.vector z) =
      g (D.vector x ⊗ₜ[K] D.vector y ⊗ₜ[K] D.vector z)) : f = g := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply TensorProduct.ext
  apply (D.P X).linear_ext D.u D.t
  intro i
  apply (D.P Y).linear_ext D.u D.t
  intro j
  apply (D.P Z).linear_ext D.u D.t
  exact fun l => h _ _ _ ((D.P X).i i) ((D.P Y).i j) ((D.P Z).i l)

end SuperFrame.Reduction
end CatLib
