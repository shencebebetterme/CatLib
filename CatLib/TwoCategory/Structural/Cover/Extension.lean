/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:12:27 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Transgression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # An explicit group extension killing a four-cocycle

For a normalized scalar four-cocycle with finite coefficients we give
a direct construction of the cover in Décoppet, *Drinfeld Centers and
Morita Equivalence Classes of Fusion 2-Categories*, Lemma 4.2.3, in
degree four with trivial action. Two dimension shifts are combined in
one formula. An element over `g` records a function `G × G → A` which
is one on the axes. The kernel is abelian and the primitive is just
evaluation of this function on the preceding two degrees.
-/

@[expose] public section
namespace CatLib.TwoCategory.Structural
open Pointed
universe u v
variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- Normalized scalar data on the group of degrees. -/
structure Twist (G : Type u) (A : Type v) [Group G] [CommGroup A] where
  value : G → G → G → G → A
  law : IsFourCocycle value
  norm : Normalized value

namespace Twist
variable (D : Twist G A)

/-- An element of the covering group, in coordinates over `degree`. -/
@[ext] structure Cover (D : Twist G A) where
  degree : G
  entry : G → G → A
  row : ∀ y, entry 1 y = 1
  col : ∀ x, entry x 1 = 1

namespace Cover
variable {D}

/-- The translated factor set contributed by the second coordinate. -/
def factor (g : G) (b : D.Cover) (x y : G) : A :=
  b.entry (x*g) y * b.entry g x / b.entry g (y*x) * D.value y x g b.degree

theorem factor_row (g : G) (b : D.Cover) (y : G) : factor g b 1 y = 1 := by
  simp [factor, D.norm.one_second, b.col]

theorem factor_col (g : G) (b : D.Cover) (x : G) : factor g b x 1 = 1 := by
  simp [factor, D.norm.one_left, b.col]

instance : Mul D.Cover where
  mul a b := ⟨a.degree*b.degree, fun x y => a.entry x y * factor a.degree b x y,
    by simp [factor_row, a.row], by simp [factor_col, a.col]⟩

@[simp] theorem degree_mul (a b : D.Cover) : (a*b).degree = a.degree*b.degree := rfl
theorem entry_mul (a b : D.Cover) (x y : G) :
    (a*b).entry x y = a.entry x y * factor a.degree b x y := rfl

/-- The bar equation on `(y,x,g,h,i)` is exactly associativity of the
multiplication in the fibre over `g*h*i`. -/
theorem assoc (a b c : D.Cover) : a*b*c = a*(b*c) := by
  apply Cover.ext
  · simp [mul_assoc]
  funext x y
  have e := congrArg Additive.ofMul (D.law y x a.degree b.degree c.degree)
  apply Additive.ofMul.injective
  simp only [entry_mul, degree_mul, factor, mul_assoc, ofMul_mul, ofMul_div] at e ⊢
  linear_combination (norm := abel) -e

instance : One D.Cover where
  one := ⟨1, fun _ _ => 1, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem degree_one : (1 : D.Cover).degree = 1 := rfl
@[simp] theorem entry_one (x y : G) : (1 : D.Cover).entry x y = 1 := rfl

instance : Inv D.Cover where
  inv a := ⟨a.degree⁻¹, fun x y => (factor a.degree⁻¹ a x y)⁻¹,
    by simp [factor_row], by simp [factor_col]⟩

instance : Group D.Cover where
  mul_assoc := assoc
  one_mul a := by
    apply Cover.ext
    · simp
    funext x y
    simp [entry_mul, factor, a.row, D.norm.one_third]
  mul_one a := by
    apply Cover.ext
    · simp
    funext x y
    simp [entry_mul, factor, D.norm.one_right]
  inv_mul_cancel a := by
    apply Cover.ext
    · exact inv_mul_cancel a.degree
    funext x y
    exact inv_mul_cancel (factor a.degree⁻¹ a x y)

end Cover

/-- The covering map forgets the function. -/
def projection : D.Cover →* G where
  toFun := Cover.degree
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The section on sets has no multiplicativity requirement. -/
def lift (g : G) : D.Cover :=
  ⟨g, fun _ _ => 1, fun _ => rfl, fun _ => rfl⟩

theorem onto : Function.Surjective D.projection := fun g => ⟨D.lift g, rfl⟩

instance [Finite G] [Finite A] : Finite D.Cover :=
  Finite.of_injective (fun a : D.Cover => (a.degree, a.entry))
    fun _ _ h => Cover.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem kernel_comm (a b : D.projection.ker) : a*b = b*a := by
  have ha : a.val.degree = 1 := a.property
  have hb : b.val.degree = 1 := b.property
  apply Subtype.ext
  apply Cover.ext
  · simp [ha, hb]
  funext x y
  simp [Cover.entry_mul, Cover.factor, ha, hb, a.val.row, b.val.row, D.norm.one_right, mul_comm]

/-- A normalized primitive of the inflated cochain. -/
def primitive (a b c : D.Cover) := (c.entry b.degree a.degree)⁻¹

theorem unital : IsNormalizedAssociator D.primitive := by
  constructor <;> intro a b <;> simp [primitive, b.row, b.col]

theorem boundary (a b c d : D.Cover) :
    D.value (D.projection a) (D.projection b) (D.projection c) (D.projection d) =
      fourCoboundary D.primitive a b c d := by
  apply Additive.ofMul.injective
  change Additive.ofMul (D.value a.degree b.degree c.degree d.degree) = _
  simp only [primitive, fourCoboundary, Cover.entry_mul, Cover.degree_mul, Cover.factor,
    ofMul_mul, ofMul_inv, ofMul_div]
  abel

end Twist
end CatLib.TwoCategory.Structural
