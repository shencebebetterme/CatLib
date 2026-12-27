/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:26:21 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Bounds
public import CatLib.TwoCategory.Structural.Dimension.Invariance
public import CatLib.TwoCategory.Structural.Connected.Finite
public import CatLib.TwoCategory.Local.Recognition
public import CatLib.TwoCategory.Local.Finite

/-! # The contribution of a component and recognition of equality

The full bicategory of condensates of a simple object has dimension
equal to the weight of its component. With sums and simple decompositions,
the upper bound on the entire dimension is attained precisely when each
of these bicategories is biequivalent to 2Vect.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v w t

section General
variable (k : Type t) [Field k] {B : Type v} [Bicategory.{w,u} B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] (X : B) [SimpleObject X]

instance Component.finiteComponents : Finite (Components k (Component X)) := by
  let := (connected_iff_subsingleton_components k).mp (Component.connected k X)
  infer_instance

variable [IsAlgClosed k] [CharZero k]

/-- The weight of `[X]` equals the dimension of the full bicategory of
2-condensates of `X`. The inclusion is the identity on each hom category. -/
theorem Component.dimension_eq : dimension k (Component X) = (loopDim k X)⁻¹ := by
  let : SimpleObject (Component.base X) := inferInstanceAs (SimpleObject X)
  rw [dimension_of_connected k _ (Component.connected k X) (Component.base X)]
  let F := (Component.inclusion X).toPseudofunctor
  let Z := Component.base X
  let : SimpleObject (F.obj Z) := inferInstanceAs (SimpleObject X)
  let : (F.mapFunctor Z Z).IsEquivalence := inferInstanceAs (𝟭 (X ⟶ X)).IsEquivalence
  let : (F.mapFunctor Z Z).Linear k := inferInstanceAs ((𝟭 (X ⟶ X)).Linear k)
  exact congrArg Inv.inv (loopDim_map k F Z)

/-- A decomposition of the dimension as a sum of dimensions of actual
connected bicategories, for any system of simple representatives. -/
theorem dimension_eq_sum_components [Finite (Components k B)]
    {ι : Type*} [Fintype ι] (D : ι → B) [∀ i, SimpleObject (D i)]
    (h : Function.Bijective fun i => componentOf k (D i)) :
    dimension k B = ∑ i, dimension k (Component (D i)) := by
  rw [dimension_eq_sum_equiv k B (Equiv.ofBijective _ h)]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg Inv.inv (componentDim_componentOf k (D i))).trans (Component.dimension_eq k (D i)).symm

end General

section Recognition
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {B : Type v}
    [Bicategory.{u+1,u+1} B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]
    (sums : HasFiniteSums B) (dec : HasSimpleDecompositions B)
include sums dec

/-- A connected model with a chosen simple object has dimension one
precisely when it is biequivalent to 2Vect. -/
theorem dimension_eq_one_iff_twoVect [Finite (Components k B)]
    (h : Connected B) (X : B) [SimpleObject X] :
    dimension k B = 1 ↔ Nonempty (Biequivalence B (TwoVect.{u,u+1} k)) := by
  rw [dimension_of_connected k B h X, inv_eq_one, loopDim_eq_one_iff]
  exact ⟨fun r => ⟨Comparison.twoVectOfConnected k X sums dec h r⟩,
    fun ⟨e⟩ => (Nat.card_eq_one_iff_unique.mp
      (TwoVect.BraidedModCat.rank_one_of_biequivalence e X)).1⟩

/-- Equality in the component-count bound has a categorical meaning,
even without global nonunital condensation completeness. -/
theorem dimension_eq_card_iff_components_twoVect [Finite (Components k B)] :
    dimension k B = Nat.card (Components k B) ↔
      ∀ X : B, SimpleObject X → Nonempty (Biequivalence (Component X) (TwoVect.{u,u+1} k)) := by
  rw [dimension_eq_card_iff]
  apply forall_congr'
  intro X
  apply forall_congr'
  intro s
  let : SimpleObject (Component.base X) := s
  rw [← dimension_eq_one_iff_twoVect k (Component.sums sums)
      (Component.decompositions dec) (Component.connected k X) (Component.base X),
    Component.dimension_eq, inv_eq_one, loopDim_eq_one_iff]

end Recognition
end CatLib.TwoCategory
