/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:13:13 +08:00
-/
module
public import CatLib.TwoCategory.ComponentClasses
public import CatLib.TwoCategory.SimpleObjectClass

public import CatLib.TwoCategory.StateSum.TenJ.Spherical
public import CatLib.TwoCategory.Structural.Dimension.Presemisimple
public import CatLib.TwoCategory.Structural.Dimension.Cyclotomic

/-! # The skeletal colours and local normalization factors

Douglas–Reutter, Definitions 3.3.11 and 3.3.12. Edge labels are simple
objects up to equivalence. Triangle labels are simple 1-cells up to
isomorphism. The edge term involves the number of inequivalent simple
objects in its connected component, which need not be one.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [∀ X Y : B, Abelian (X ⟶ Y)]

/-- The skeletal edge colours of a finite presemisimple 2-category. -/
abbrev Edge (B : Type u) [Bicategory.{w,v} B] [∀ X Y : B, Abelian (X ⟶ Y)] :=
  SimpleObjectClass B

namespace Edge
export SimpleObjectClass (of_obj of_eq_iff finite)

abbrev obj (x : Edge B) : B := SimpleObjectClass.obj x
abbrev of (X : B) [SimpleObject X] : Edge B := SimpleObjectClass.of X

variable (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] [FinitePresemisimple k B]

@[instance_reducible] def fintype : Fintype (Edge B) :=
  @Fintype.ofFinite (Edge B) (finite (FinitePresemisimple.finiteSimples (k := k)))

/-- Connected component of the chosen representative. -/
def component (x : Edge B) : Components k B := x.componentOfClass

theorem onto : Function.Surjective (component k (B := B)) :=
  SimpleObjectClass.component_surjective

/-- The correction `n(X)` counts all skeletal edge colours in the component. -/
def count (x : Edge B) : ℕ := SimpleObjectClass.countInComponent (x.component k)

theorem count_pos (x : Edge B) : 0 < x.count k := by
  let := fintype k (B := B)
  let : Nonempty {y : Edge B // y.component k = x.component k} := ⟨⟨x,rfl⟩⟩
  change 0 < Nat.card {y : Edge B // y.component k = x.component k}
  exact Nat.card_pos

variable [IsAlgClosed k] [CharZero k] [Strict B] {G : MonoidStructure B}
    [SimpleObject G.unit] (S : Surface G) (h : TensorLinear k G)

/-- Object dimension as the surface trace of the identity on its identity strand. -/
def sphere (x : Edge B) : k := (S.trace k h _ _).tr (𝟙 x.obj) (𝟙 _)

omit [CharZero k] in
theorem sphere_ne_zero (x : Edge B) : x.sphere k S h ≠ 0 :=
  S.planar.sphere_ne_zero k h (S.positive x.obj)

/-- The denominator `d(X)` of a simple region in Douglas–Reutter, Appendix B. -/
def denominator (x : Edge B) : k := x.sphere k S h * loopDim k x.obj * x.count k

/-- The local factor `(dim(X) * dim(End X) * n(X))⁻¹`. -/
def weight (x : Edge B) : k := (x.denominator k S h)⁻¹

theorem denominator_ne_zero (x : Edge B) : x.denominator k S h ≠ 0 :=
  mul_ne_zero (mul_ne_zero (x.sphere_ne_zero k S h)
    (loopDim_ne_zero k x.obj)) (Nat.cast_ne_zero.mpr (x.count_pos k).ne')

theorem weight_ne_zero (x : Edge B) : x.weight k S h ≠ 0 :=
  inv_ne_zero (x.denominator_ne_zero k S h)

omit [CharZero k] in
/-- The sphere cancels in the local factor before summing over colours. -/
theorem sphere_mul_weight (x : Edge B) :
    x.sphere k S h * x.weight k S h =
      (loopDim k x.obj)⁻¹ * (x.count k : k)⁻¹ := by
  rw [weight, denominator, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (x.sphere_ne_zero k S h), one_mul]

/-- The normalized local factor lies in the real cyclotomic field,
independently of the chosen sphere evaluation. -/
theorem sphere_mul_weight_real (x : Edge B) :
    x.sphere k S h * x.weight k S h ∈ maxCyclotomicReal k := by
  rw [sphere_mul_weight]
  exact mul_mem (inv_mem (loopDim_arithmetic k x.obj).1) (inv_mem (natCast_mem _ _))

/-- One finite cyclotomic field contains the global normalization, its
inverse, and every normalized edge factor. -/
theorem weights_cyclotomic :
    ∃ n : ℕ, n ≠ 0 ∧ dimension k B ∈ indicatorValueField k n ∧
      (dimension k B)⁻¹ ∈ indicatorValueField k n ∧
      ∀ x : Edge B, x.sphere k S h * x.weight k S h ∈ indicatorValueField k n := by
  obtain ⟨n, hn, d, _, m⟩ := dimension_cyclotomic k B
  refine ⟨n, hn, d, inv_mem d, fun x => ?_⟩
  rw [sphere_mul_weight]
  exact mul_mem (inv_mem (m x.obj)) (inv_mem (natCast_mem _ _))

/-- The component multiplicity cancels exactly in the sum of edge weights
against their sphere evaluations. Each component contributes once. -/
theorem weighted_spheres [Fintype (Edge B)] :
    ∑ x : Edge B, x.sphere k S h * x.weight k S h = dimension k B := by
  let := Fintype.ofFinite (Components k B)
  rw [dimension_eq_sum, ← Fintype.sum_fiberwise (component k)]
  refine Finset.sum_congr rfl fun c _ => ?_
  let I := {x : Edge B // x.component k = c}
  have e (x : I) :
      x.val.sphere k S h * x.val.weight k S h =
        (componentDim k c)⁻¹ * (Fintype.card I : k)⁻¹ := by
    have hx : x.val.count k = Fintype.card I := by
      rw [count, x.property]
      exact Nat.card_eq_fintype_card (α := I)
    have d : loopDim k x.val.obj = componentDim k c :=
      (componentDim_componentOf k x.val.obj).symm.trans (congrArg (componentDim k) x.property)
    rw [sphere_mul_weight, hx, d]
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨x,hx⟩ := onto k c
  let : Nonempty I := ⟨⟨x,hx⟩⟩
  have n : (Fintype.card I : k) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := I)).ne'
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ n, mul_one]

end Edge
end CatLib.TwoCategory.StateSum.TenJ
