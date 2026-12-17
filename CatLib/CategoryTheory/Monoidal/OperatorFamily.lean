/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:03:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SymmetricOperators
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Commutative systems of operators

A system `S` specifies linear spaces of families `aₙ : Wₙ ⊗ X ⟶ Wₙ`,
closed under changing parameters and taking products. Its characters
evaluate the operators with parameter `𝟙` multiplicatively. No object
representing the spaces `S(X)` is assumed to exist.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Operators at each finite stage, with the same parameter `X`. -/
abbrev OperatorFamily (W : ℕ → C) (X : C) := ∀ n, W n ⊗ X ⟶ W n

namespace OperatorFamily
variable {W : ℕ → C} {X Y Z X' Y' : C} (a : OperatorFamily W X) (b : OperatorFamily W Y)
  (c : OperatorFamily W Z)

/-- Substitute `f : Z ⟶ X` in the parameter slot. -/
def pre (f : Z ⟶ X) : OperatorFamily W Z := fun n => W n ◁ f ≫ a n

/-- Apply two families in sequence, parametrized by `X ⊗ Y`. -/
def product : OperatorFamily W (X ⊗ Y) := fun n => operatorProduct (a n) (b n)

/-- The family acting by identities at every stage. -/
def unit (W : ℕ → C) : OperatorFamily W (𝟙_ C) := fun n => (ρ_ (W n)).hom

@[simp] theorem pre_id : a.pre (𝟙 X) = a := by funext n; simp [pre]

theorem pre_comp (f : Y ⟶ X) (g : Z ⟶ Y) : (a.pre f).pre g = a.pre (g ≫ f) := by
  funext n
  simp only [pre, whiskerLeft_comp, Category.assoc]

theorem product_assoc : (a.product b).product c =
    (a.product (b.product c)).pre (α_ X Y Z).hom :=
  funext fun _ => operatorProduct_assoc _ _ _

theorem product_natural (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (a.pre f).product (b.pre g) = (a.product b).pre (f ⊗ₘ g) :=
  funext fun _ => operatorProduct_natural _ _ _ _

@[simp] theorem product_unit_left : (unit W).product a = a.pre (λ_ X).hom :=
  funext fun _ => operatorProduct_unit_left _

@[simp] theorem product_unit_right : a.product (unit W) = a.pre (ρ_ X).hom :=
  funext fun _ => operatorProduct_unit_right _

variable [Preadditive C] [MonoidalPreadditive C]

@[simp] theorem pre_zero : a.pre (0 : Z ⟶ X) = 0 := by
  funext n
  simp [pre]

theorem pre_add (f g : Z ⟶ X) : a.pre (f + g) = a.pre f + a.pre g := by
  funext n
  simp [pre, Preadditive.add_comp]

omit [MonoidalPreadditive C] in
@[simp] theorem zero_pre (f : Z ⟶ X) : (0 : OperatorFamily W X).pre f = 0 := by
  funext n
  simp [pre]

omit [MonoidalPreadditive C] in
theorem add_pre (a' : OperatorFamily W X) (f : Z ⟶ X) :
    (a + a').pre f = a.pre f + a'.pre f := by
  funext n
  simp [pre, Preadditive.comp_add]

theorem add_product (a' : OperatorFamily W X) :
    (a + a').product b = a.product b + a'.product b := by
  funext n
  simp [product, operatorProduct, Preadditive.comp_add, Preadditive.add_comp]

omit [MonoidalPreadditive C] in
theorem product_add (b' : OperatorFamily W Y) :
    a.product (b + b') = a.product b + a.product b' := by
  funext n
  simp [product, operatorProduct, Preadditive.comp_add]

omit [MonoidalPreadditive C] in
@[simp] theorem neg_pre (f : Z ⟶ X) : (-a).pre f = -a.pre f := by
  funext n
  simp [pre]

@[simp] theorem zero_product : (0 : OperatorFamily W X).product b = 0 := by
  funext n
  simp [product, operatorProduct]

omit [MonoidalPreadditive C] in
@[simp] theorem product_zero : a.product (0 : OperatorFamily W Y) = 0 := by
  funext n
  simp [product, operatorProduct]

@[simp] theorem neg_product : (-a).product b = -(a.product b) := by
  funext n
  have e : (-a n) ▷ Y = -(a n ▷ Y) := by
    change (tensorRight Y).map (-a n) = -(tensorRight Y).map (a n)
    rw [Functor.map_neg]
  simp [product, operatorProduct, e]

variable {k : Type*} [Field k] [Linear k C]

theorem pre_smul [MonoidalLinear k C] (r : k) (f : Z ⟶ X) :
    a.pre (r • f) = r • a.pre f := by
  funext n
  simp only [pre, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Pi.smul_apply]

omit [MonoidalPreadditive C] in
theorem smul_pre (r : k) (f : Z ⟶ X) :
    (r • a).pre f = r • a.pre f := by
  funext n
  simp only [pre, Pi.smul_apply, Linear.comp_smul]

theorem smul_product [MonoidalLinear k C] (r : k) :
    (r • a).product b = r • a.product b := by
  funext n
  simp only [product, operatorProduct, Pi.smul_apply, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]

omit [MonoidalPreadditive C] in
theorem product_smul (r : k) :
    a.product (r • b) = r • a.product b := by
  funext n
  simp only [product, operatorProduct, Pi.smul_apply, Linear.comp_smul]

end OperatorFamily

open OperatorFamily
variable [SymmetricCategory C] [Preadditive C] (k : Type*) [Field k] [Linear k C]

/-- A unital system of commuting operators, stable under substitution.
The spaces `S(X)` need not be finite-dimensional. -/
structure OperatorSystem (W : ℕ → C) where
  space (X : C) : Submodule k (OperatorFamily W X)
  one : unit W ∈ space (𝟙_ C)
  pre {X Y : C} {a : OperatorFamily W X} : a ∈ space X → ∀ f : Y ⟶ X, a.pre f ∈ space Y
  product {X Y : C} {a : OperatorFamily W X} {b : OperatorFamily W Y} :
    a ∈ space X → b ∈ space Y → a.product b ∈ space (X ⊗ Y)
  comm {X Y : C} {a : OperatorFamily W X} {b : OperatorFamily W Y} :
    a ∈ space X → b ∈ space Y → a.product b = (b.product a).pre (β_ X Y).hom

namespace OperatorSystem
variable {k} {W : ℕ → C} (S : OperatorSystem k W)

/-- A linear functional multiplicative on the scalar part of the system.
Values on the complementary subspace have no significance. -/
structure CharacterOver (K : Type*) [Field K] [Algebra k K] where
  eval : OperatorFamily W (𝟙_ C) →ₗ[k] K
  one : eval (unit W) = 1
  mul {a b : OperatorFamily W (𝟙_ C)} : a ∈ S.space _ → b ∈ S.space _ →
    eval ((a.product b).pre (λ_ (𝟙_ C)).inv) = eval a * eval b

/-- A character with values in the original ground field. -/
abbrev Character := S.CharacterOver k

end OperatorSystem
end CatLib
