/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:20:58 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Bounds
public import CatLib.TwoCategory.Pointed.Graded.Loops
public import CatLib.TwoCategory.Modules.Generator

/-! # Computing dimensions of 2-vector spaces and module bicategories

The graded calculation uses the actual classification of simple objects
and the equivalence of components with the grading set. For modules,
the loops at the regular object recover the acting fusion category.
These computations do not assume nonunital condensation completeness.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v w t p q
variable (k : Type u) [Field k] [IsAlgClosed k]

namespace GradedTwoVect
variable (G : Type w) [Finite G]

instance finiteComponents : Finite (Components k (GradedTwoVect k G)) :=
  Finite.of_surjective (components k G) (components k G).surjective

/-- A finite grading set contributes one unit per grade, including
the empty case. Neither multiplication nor an enumeration is required. -/
theorem dimension_eq [CharZero k] :
    dimension k (GradedTwoVect k G) = Nat.card G := by
  rw [Nat.card_congr (components k G)]
  exact dimension_eq_card k _ fun X s => (Nat.card_eq_one_iff_unique.mp (loop_rank X s)).1

end GradedTwoVect

namespace TwoVect
instance finiteComponents : Finite (Components k (TwoVect.{u,u+1} k)) := by
  let := uniqueComponent (k := k)
  infer_instance

/-- The dimension of ordinary 2-vector spaces is one. -/
@[simp] theorem dimension_eq [CharZero k] : dimension k (TwoVect.{u,u+1} k) = 1 := by
  rw [dimension_of_connected k _ connected (vect k)]
  have h : Nat.card (SimpleClass (vect k ⟶ vect k)) = 1 := by
    rw [rank_hom, rank_vect, one_mul]
  rw [(loopDim_eq_one_iff k _).mpr (Nat.card_eq_one_iff_unique.mp h).1, inv_one]

end TwoVect

namespace ModCat
variable [CharZero k] (C : Type w) [Category.{v} C] [FusionCategory k C]

instance finiteComponents : Finite (Components k (ModCat.{v,w} k C)) := by
  let := (connected_iff_subsingleton_components k).mp (connected k C)
  infer_instance

/-- The regular module is simple and represents the unique component.
The tensor equivalence `C ≌ EndMonoidal (regular k C)` computes its weight. -/
theorem dimension_eq :
    dimension k (ModCat.{v,w} k C) = (FusionCategory.intrinsicDim k C)⁻¹ := by
  let := (simple_regular_iff k C).mpr (FusionCategory.simpleUnit k)
  rw [dimension_of_connected k _ (connected k C) (regular k C)]
  let := endFusion k (regular k C)
  exact congrArg Inv.inv (FusionCategory.intrinsicDim_equivalence (k := k) (regularEnd k C)).symm

/-- The module bicategories of two Morita partners have equal dimension. -/
theorem dimension_of_morita {D : Type p} [Category.{q} D] [FusionCategory k D]
    (h : AreCategoricallyMoritaEquivalent.{t,v} k C D) :
    dimension k (ModCat.{v,w} k C) = dimension k (ModCat.{q,p} k D) := by
  rw [dimension_eq k C, dimension_eq k D, FusionCategory.intrinsicDim_morita h]

/-- Abbreviation that fixes the universe of the module categories to
that of the regular module. -/
abbrev regularDimension : k := dimension k (ModCat.{v,w} k C)

open FusionCenter in
/-- Squaring the dimension of `Mod(C)` gives the dimension of modules
over the ordinary Drinfeld center of `C`. -/
theorem dimension_center :
    letI := FusionCategory.center k C
    regularDimension k (Center C) = (regularDimension k C) ^ 2 := by
  let := FusionCategory.center k C
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k (Center C)
  unfold regularDimension
  rw [dimension_eq k C, dimension_eq k (Center C),
    FusionCategory.intrinsicDim_eq k C (simpleDoubleDualIso k),
    FusionCategory.intrinsicDim_eq k (Center C) (simpleDoubleDualIso k),
    center_dimension_square (simpleDoubleDualIso (C := C) k), inv_pow]

end ModCat
end CatLib.TwoCategory
