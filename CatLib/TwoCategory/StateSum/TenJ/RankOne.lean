/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:18:25 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Partition
public import CatLib.TwoCategory.Structural.Dimension.Bounds
public import CatLib.TwoCategory.Local.TrivialComponent

/-! # Rank-one loop categories and the pointed normalization

For simple objects with rank-one loop categories, a nonzero 1-cell
already detects equivalence. Hence each component contains exactly one
edge colour. With unit dimensions of simple strands the only scalar
left outside the 10j amplitudes is the vertex normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [∀ X Y : B, Abelian (X ⟶ Y)]
    (k : Type t) [Field k] [IsAlgClosed k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B] (one : ∀ X : B, SimpleObject X → Subsingleton (SimpleClass (X ⟶ X)))

include one

/-- The component map on edge colours is a bijection. -/
theorem Edge.component_bijective : Function.Bijective (Edge.component k (B := B)) := by
  refine ⟨?_, Edge.onto k⟩
  intro x y e
  have l := (componentOf_eq_iff k x.obj y.obj).mp e
  exact (of_obj x).symm.trans (((of_eq_iff _ _).mpr
    (l.equivalent_of_rank_one k (one x.obj inferInstance))).trans (of_obj y))

/-- There is one edge colour in the component of each simple object. -/
theorem Edge.count_one (x : Edge B) : x.count k = 1 := by
  let : Unique {y : Edge B // y.component k = x.component k} := {
    default := ⟨x,rfl⟩
    uniq y := Subtype.ext ((Edge.component_bijective k one).injective y.property) }
  change Nat.card {y : Edge B // y.component k = x.component k} = 1
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

variable [CharZero k] [Strict B] {G : MonoidStructure B}
    [SimpleObject G.unit] (S : Surface G) (h : TensorLinear k G)

/-- The remaining edge weight is just the inverse sphere evaluation. -/
theorem Edge.weight_rank_one (x : Edge B) :
    x.weight k S h = (x.sphere k S h)⁻¹ := by
  rw [weight, denominator, count_one k one, (loopDim_eq_one_iff k x.obj).mpr (one _ inferInstance)]
  simp

variable {E : Type*} {T : E × E × E → Type*} {ι σ : Type*}
    [Fintype E] [∀ a, Fintype (T a)] [Fintype ι] [Fintype σ] (K : Geometry T ι σ)

/-- Under unit simple dimensions the denominator is the number of
edge colours to the number of vertices. Edge and triangle constraints
are still enforced by the actual hom categories. -/
theorem Geometry.partition_unit_dimensions
    (unitDim : ∀ {X Y : B} (f : X ⟶ Y), Simple f → (S.trace k h X Y).tr f (𝟙 f) = 1) :
    letI := colorFintype k G T
    K.partition k S h = ((Nat.card (Edge B) : k) ^ K.vertices)⁻¹ *
      ∑ c : Coloring G T, (K.network G c.1 c.2).amplitude S h := by
  let := colorFintype k G T
  have edgeOne (x : Edge B) : x.weight k S h = 1 := by
    rw [Edge.weight_rank_one k one, Edge.sphere, unitDim _ inferInstance, inv_one]
  have triangleOne (x : E → Edge B) (f : Extension G x T) : triangleFactor k S h x f = 1 :=
    Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun j _ => unitDim _ inferInstance
  have dim : dimension k B = (Nat.card (Edge B) : k) := by
    rw [dimension_eq_card k B one, Nat.card_congr
      (Equiv.ofBijective _ (Edge.component_bijective k one)).symm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [term, weight, edgeOne, triangleOne, Finset.prod_const_one, dim, mul_one, inv_pow]

end CatLib.TwoCategory.StateSum.TenJ
