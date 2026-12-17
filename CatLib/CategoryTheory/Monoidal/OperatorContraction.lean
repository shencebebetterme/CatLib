/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:06:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorFamily
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Contraction tests on commutative operator systems

An operator with parameter `V ⊗ X` can be contracted against an operator
with parameter `Y` using any `e : 𝟙 ⟶ X ⊗ Y`. Contracting a pure product
`a ⊗ x` leaves `a` multiplied by the scalar operator for the pairing of
`x` and `y`. A character therefore extends recursively to tests of words.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {W : ℕ → C} {V X Y Z : C}

namespace OperatorFamily
variable (a : OperatorFamily W V) (x : OperatorFamily W X) (y : OperatorFamily W Y)

theorem pre_product_left (f : Z ⟶ V) :
    (a.pre f).product x = (a.product x).pre (f ▷ X) := by
  simpa only [pre_id, tensorHom_id] using a.product_natural x f (𝟙 X)

theorem pre_product_right (f : Z ⟶ X) :
    a.product (x.pre f) = (a.product x).pre (V ◁ f) := by
  simpa only [pre_id, id_tensorHom] using a.product_natural x (𝟙 V) f

/-- Multiplication by an operator with unit parameter. -/
def scale (r : OperatorFamily W (𝟙_ C)) : OperatorFamily W V :=
  (a.product r).pre (ρ_ V).inv

theorem scale_pre (r : OperatorFamily W (𝟙_ C)) (f : Z ⟶ V) :
    (a.scale r).pre f = (a.pre f).scale r := by
  rw [scale, scale, pre_product_left, pre_comp, pre_comp, rightUnitor_inv_naturality]

/-- Contract the last parameter of `a` against `y` by the cup `e`. -/
def contract (p : OperatorFamily W (V ⊗ X)) (e : 𝟙_ C ⟶ X ⊗ Y) (b : OperatorFamily W Y) :
    OperatorFamily W V :=
  (p.product b).pre ((ρ_ V).inv ≫ V ◁ e ≫ (α_ V X Y).inv)

theorem contract_product (e : 𝟙_ C ⟶ X ⊗ Y) :
    (a.product x).contract e y = a.scale ((x.product y).pre e) := by
  rw [contract, scale, pre_product_right, product_assoc, pre_comp, pre_comp, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- Precomposition in the parameter is linear in the operator. -/
def preLinear (f : Z ⟶ V) : OperatorFamily W V →ₗ[k] OperatorFamily W Z where
  toFun a := a.pre f
  map_add' a b := a.add_pre b f
  map_smul' r a := a.smul_pre r f

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Appending `x` on the right is linear. -/
def appendLinear (V : C) (x : OperatorFamily W X) :
    OperatorFamily W V →ₗ[k] OperatorFamily W (V ⊗ X) where
  toFun a := a.product x
  map_add' a b := a.add_product x b
  map_smul' r a := a.smul_product x r

/-- Contracting the last parameter is a linear map. -/
def contractLinear (V : C) (e : 𝟙_ C ⟶ X ⊗ Y) (b : OperatorFamily W Y) :
    OperatorFamily W (V ⊗ X) →ₗ[k] OperatorFamily W V :=
  (preLinear k ((ρ_ V).inv ≫ V ◁ e ≫ (α_ V X Y).inv)).comp (appendLinear k (V ⊗ X) b)

end OperatorFamily

open OperatorFamily
variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [SymmetricCategory C]
  {S : OperatorSystem k W}
namespace OperatorSystem

/-- A scalar operator can move past a factor in a commuting system. -/
theorem scale_product (a : OperatorFamily W V) {r : OperatorFamily W (𝟙_ C)}
    {y : OperatorFamily W Y} (hr : r ∈ S.space _) (hy : y ∈ S.space _) :
    (a.scale r).product y = (a.product y).scale r := by
  rw [scale, scale, pre_product_left, product_assoc, S.comm hr hy, pre_product_right,
    pre_comp, pre_comp, product_assoc, pre_comp, braiding_tensorUnit_left]
  congr 1
  monoidal

theorem contract_scale (a : OperatorFamily W (V ⊗ X)) (e : 𝟙_ C ⟶ X ⊗ Y)
    {r : OperatorFamily W (𝟙_ C)} {y : OperatorFamily W Y}
    (hr : r ∈ S.space _) (hy : y ∈ S.space _) :
    (a.scale r).contract e y = (a.contract e y).scale r := by
  rw [contract, contract, scale_product a hr hy, scale_pre]

namespace Character
variable {K : Type*} [Field K] [Algebra k K] (χ : S.CharacterOver K)

/-- A test extending the scalar character to operators with parameter `V`.
It satisfies `t(a · r) = t(a) χ(r)` for all scalar operators `r` in `S`. -/
structure Test (V : C) where
  eval : OperatorFamily W V →ₗ[k] K
  scale {a : OperatorFamily W V} {r : OperatorFamily W (𝟙_ C)} :
    a ∈ S.space _ → r ∈ S.space _ → eval (a.scale r) = eval a * χ.eval r

/-- The scalar character itself tests the empty word. -/
def scalarTest : Test χ (𝟙_ C) where
  eval := χ.eval
  scale ha hr := by
    rw [OperatorFamily.scale, ← unitors_inv_equal]
    exact χ.mul ha hr

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  {χ : S.CharacterOver K} (t : Test χ V) (e : 𝟙_ C ⟶ X ⊗ Y) {y : OperatorFamily W Y}

/-- Extend a test by pairing its final argument with `y`. -/
def Test.extend (hy : y ∈ S.space _) : Test χ (V ⊗ X) where
  eval := t.eval.comp (contractLinear k V e y)
  scale {a r} ha hr := by
    change t.eval ((a.scale r).contract e y) = t.eval (a.contract e y) * χ.eval r
    rw [contract_scale a e hr hy]
    exact t.scale (S.pre (S.product ha hy) _) hr

/-- Pure products evaluate as a product of scalar pairings. -/
theorem Test.extend_product (hy : y ∈ S.space _) {a : OperatorFamily W V}
    {x : OperatorFamily W X} (ha : a ∈ S.space _) (hx : x ∈ S.space _) :
    (t.extend e hy).eval (a.product x) = t.eval a * χ.eval ((x.product y).pre e) := by
  change t.eval ((a.product x).contract e y) = _
  rw [contract_product]
  exact t.scale ha (S.pre (S.product hx hy) e)

end Character
end OperatorSystem
end CatLib
