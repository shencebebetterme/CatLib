/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:34:08 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.DimensionOne
public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.FusionCategory.Pointed.Isometry
public import CatLib.FusionCategory.Pointed.TrivialFormFiber
public import CatLib.TensorCategory.Functor.Equivalence.Laws
import CatLib.TensorCategory.Grothendieck.PerronValues.Properties

/-! # Recognition of the braided rank-one category

A rank-one fusion category is pointed with the trivial pre-metric group.
This gives a linear braided equivalence with vector spaces without imposing
any relationship between the field and hom universes.
-/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory PointedBraiding TensorCategory
open scoped FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

theorem fusionGlobalFPDim_eq_one_iff_rank_one :
    fusionGlobalFPDim (C := C) k = 1 ↔ Nat.card (SimpleClass C) = 1 := by
  rw [fusionGlobalFPDim_eq_one_iff_unitClass, Nat.card_eq_one_iff_unique]
  exact ⟨fun h => ⟨⟨fun i j => (h i).trans (h j).symm⟩,⟨fusionUnitClass k⟩⟩,
    fun h _ => h.1.elim _ _⟩

theorem pointed_of_rank_one (one : Nat.card (SimpleClass C) = 1) :
    IsPointedTensorCategory (C := C) := by
  let := SimpleClass.fintype k C
  rw [pointed_iff_globalFPDim_eq_rank, (fusionGlobalFPDim_eq_one_iff_rank_one k).mpr one,
    ← Nat.card_eq_fintype_card, one, Nat.cast_one]

private theorem units_of_rank_one (one : Nat.card (SimpleClass C) = 1) :
    Subsingleton (Skeleton C)ˣ := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact (simpleClassEquivTensorUnits (pointed_of_rank_one k one)).subsingleton_congr.mp
    (Nat.card_eq_one_iff_unique.mp one).1

/-- A braided fusion category has rank one if and only if it is linearly
braided equivalent to the category of finite-dimensional vector spaces. -/
theorem braided_equivalent_vec_iff_rank_one [BraidedCategory C] :
    IsBraidedEquivalent k C (FGModuleCat.{u} k) ↔ Nat.card (SimpleClass C) = 1 := by
  let := FiniteVectorSpaces.pointedFusion k
  have line : Nat.card (SimpleClass (FGModuleCat.{u} k)) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨GrothendieckRing.subsingleton_simpleClass_fgModuleCat k,
      ⟨fusionUnitClass k⟩⟩
  rw [isBraidedEquivalent_iff_nonempty]
  constructor
  · rintro ⟨E⟩
    exact (Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).trans line
  intro one
  let := PointedFusionCategory.ofExisting k C (pointed_of_rank_one k one)
  let := finiteUnits k C
  let := finiteUnits k (FGModuleCat.{u} k)
  let := units_of_rank_one k one
  let := units_of_rank_one k line
  let := uniqueOfSubsingleton (1 : (Skeleton C)ˣ)
  let := uniqueOfSubsingleton (1 : (Skeleton (FGModuleCat.{u} k))ˣ)
  rw [braided_equivalent_iff_isometry, PreMetricForm.isometry_iff]
  refine ⟨MulEquiv.ofUnique, fun x => ?_⟩
  rw [Subsingleton.elim x 1, map_one, PreMetricForm.q_one, PreMetricForm.q_one]

end CatLib
