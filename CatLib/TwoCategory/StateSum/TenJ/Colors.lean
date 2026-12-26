/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:13:13 +08:00
-/
module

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

/-- Two simple edge labels are identified by an adjoint equivalence. -/
def edgeSetoid (B : Type u) [Bicategory.{w,v} B] [∀ X Y : B, Abelian (X ⟶ Y)] :
    Setoid {X : B // SimpleObject X} where
  r X Y := Nonempty (Bicategory.Equivalence X.val Y.val)
  iseqv := ⟨fun X => ⟨Bicategory.Equivalence.id X.val⟩,
    fun h => h.map reverse, fun h g => ⟨chain h.some g.some⟩⟩

/-- The skeletal edge colours of a finite presemisimple 2-category. -/
def Edge (B : Type u) [Bicategory.{w,v} B] [∀ X Y : B, Abelian (X ⟶ Y)] :=
  Quotient (edgeSetoid B)

namespace Edge

/-- A representative for the object class. -/
def obj (x : Edge B) := (Quotient.out (s := edgeSetoid B) x).val

instance simple (x : Edge B) : SimpleObject x.obj := (Quotient.out (s := edgeSetoid B) x).property

/-- The class of a simple object. -/
def of (X : B) [s : SimpleObject X] : Edge B := Quotient.mk (edgeSetoid B) ⟨X,s⟩

@[simp] theorem of_obj (x : Edge B) : of x.obj = x :=
  Quotient.out_eq (s := edgeSetoid B) x

theorem of_eq_iff (X Y : B) [SimpleObject X] [SimpleObject Y] :
    of X = of Y ↔ Nonempty (Bicategory.Equivalence X Y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem finite (fin : FiniteSimpleObjects B) : Finite (Edge B) := by
  obtain ⟨n,r,h,s⟩ := fin
  let _ := h
  apply Finite.of_surjective (fun i => of (r i))
  intro x
  obtain ⟨i,e⟩ := s x.obj inferInstance
  exact ⟨i, ((of_eq_iff _ _).2 e).trans (of_obj x)⟩

variable (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] [FinitePresemisimple k B]

@[instance_reducible] def fintype : Fintype (Edge B) :=
  @Fintype.ofFinite (Edge B) (finite (FinitePresemisimple.finiteSimples (k := k)))

/-- Connected component of the chosen representative. -/
def component (x : Edge B) := componentOf k x.obj

theorem onto : Function.Surjective (component k (B := B)) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ X =>
    let := X.property
    let a := of X.val
    have e := (of_eq_iff a.obj X.val).mp (of_obj a)
    exact ⟨a, componentOf_eq k e.some⟩

/-- The correction `n(X)` counts all skeletal edge colours in the component. -/
def count (x : Edge B) : ℕ := Nat.card {y : Edge B // y.component k = x.component k}

theorem count_pos (x : Edge B) : 0 < x.count k := by
  let := fintype k (B := B)
  let : Nonempty {y : Edge B // y.component k = x.component k} := ⟨⟨x,rfl⟩⟩
  exact Nat.card_pos

variable [IsAlgClosed k] [CharZero k] [Strict B] {G : MonoidStructure B}
    [SimpleObject G.unit] (S : Surface G) (h : TensorLinear k G)

/-- Object dimension as the surface trace of the identity on its identity strand. -/
def sphere (x : Edge B) : k := (S.trace k h _ _).tr (𝟙 x.obj) (𝟙 _)

omit [CharZero k] in
theorem sphere_ne_zero (x : Edge B) : x.sphere k S h ≠ 0 :=
  S.planar.sphere_ne_zero k h (S.positive x.obj)

/-- The local factor `(dim(X) * dim(End X) * n(X))⁻¹`. -/
def weight (x : Edge B) : k := (x.sphere k S h * loopDim k x.obj * x.count k)⁻¹

theorem weight_ne_zero (x : Edge B) : x.weight k S h ≠ 0 := by
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero (x.sphere_ne_zero k S h)
    (loopDim_ne_zero k x.obj)) (Nat.cast_ne_zero.mpr (x.count_pos k).ne'))

omit [CharZero k] in
/-- The sphere cancels in the local factor before summing over colours. -/
theorem sphere_mul_weight (x : Edge B) :
    x.sphere k S h * x.weight k S h =
      (loopDim k x.obj)⁻¹ * (x.count k : k)⁻¹ := by
  rw [weight, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc,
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
      unfold count
      rw [x.property, Nat.card_eq_fintype_card]
    have d : loopDim k x.val.obj = componentDim k c :=
      congrArg (componentDim k) x.property
    rw [sphere_mul_weight, hx, d]
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨x,hx⟩ := onto k c
  let : Nonempty I := ⟨⟨x,hx⟩⟩
  have n : (Fintype.card I : k) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := I)).ne'
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ n, mul_one]

end Edge
end CatLib.TwoCategory.StateSum.TenJ
