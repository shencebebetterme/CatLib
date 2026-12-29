/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:26:44 +08:00
-/
module

public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Classification.RankTwo.Pivotal.PointedSpherical
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.Models.Fibonacci.Recognition
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.TensorCategory.Ribbon.UniquePivot

/-! # The nonpointed rank-two fusion rule

A numbering identifies a category's simple objects and their products.
No pivotal or braided structure is part of it. The rank-two theorem
gives such a numbering precisely in the nonpointed case.
-/

@[expose] public section
noncomputable section
namespace CatLib
universe v w
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Fibonacci

/-- Label the tensor unit by zero and the object squaring to their sum by one. -/
structure Numbering (C : Type*) [CategoryTheory.Category.{v} C] [FusionCategory ℂ C] where
  label : Fin 2 ≃ SimpleClass C
  unit : label 0 = fusionUnitClass ℂ
  square : ∀ i, categoryTable ℂ label 1 1 i = 1

namespace Numbering
variable {C : Type*} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C] (N : Numbering C)

theorem generator_ne : N.label 1 ≠ fusionUnitClass ℂ :=
  N.unit ▸ N.label.injective.ne (by decide : (1 : Fin 2) ≠ 0)

theorem generator_eq {i : SimpleClass C} (ne : i ≠ fusionUnitClass ℂ) : N.label 1 = i := by
  obtain ⟨a,rfl⟩ := N.label.surjective i
  fin_cases a
  · exact (ne N.unit).elim
  · rfl

instance : Subsingleton (Numbering C) where
  allEq N M := by
    have h : N.label = M.label := by
      ext i
      fin_cases i
      · exact N.unit.trans M.unit.symm
      · exact N.generator_eq M.generator_ne
    cases N
    cases M
    cases h
    rfl

include N

theorem rank : Nat.card (SimpleClass C) = 2 := by
  rw [← Nat.card_congr N.label]
  simp

theorem table : categoryTable ℂ N.label = RankTwo.table 1 := by
  let := SimpleClass.fintype ℂ C
  rw [RankTwo.category_table_normal_form ℂ N.label N.unit, N.square]

theorem generatorFPDim : fusionFPDim ℂ (N.label 1).rep = φ :=
  (Split.from_table N.label N.unit N.square).2.1

theorem globalFPDim_real : fusionGlobalFPDim (C := C) ℂ = 2 + φ := by
  let := SimpleClass.fintype ℂ C
  rw [fusionGlobalFPDim_numbering ℂ N.label, Fin.sum_univ_two, N.unit,
    fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit, N.generatorFPDim,
    Real.goldenRatio_sq]
  ring

theorem nonpointed : ¬ IsPointedTensorCategory (C := C) := by
  let := SimpleClass.fintype ℂ C
  intro h
  have e := (RankTwo.category_weaklyIntegral_iff ℂ N.label N.unit).mp
    ⟨_, (pointed_iff_globalFPDim_eq_rank ℂ).mp h⟩
  exact one_ne_zero ((N.square 1).symm.trans e)

theorem uniquePivot : Subsingleton (PivotalStructure C) := by
  let := SimpleClass.fintype ℂ C
  exact unique_pivot_of_fibonacci N.label N.unit N.square

theorem spherical : AdmitsSphericalStructure C := by
  let := SimpleClass.fintype ℂ C
  exact RankTwo.SphericalCover.rankTwo_admits_spherical
    (Nat.card_eq_fintype_card.symm.trans N.rank)

/-- Restricting to ribbon structures loses no braided realization of this ring. -/
theorem ribbon [BraidedCategory C] : Nonempty (RibbonStructure C) := by
  obtain ⟨p,s⟩ := N.spherical
  exact ⟨ribbonOfSphericalPivot ℂ p s⟩

theorem uniqueTwist [BraidedCategory C] : Subsingleton (BraidingTwist C) := by
  let := N.uniquePivot
  exact BraidingTwist.subsingleton_of_unique_pivot C

theorem uniqueRibbon [BraidedCategory C] : Subsingleton (RibbonStructure C) := by
  let := N.uniquePivot
  exact RibbonStructure.subsingleton_of_unique_pivot C

omit N in
/-- Recover the unit from the table of an arbitrary based realization. -/
def ofTable (e : Fin 2 ≃ SimpleClass C) (h : categoryTable ℂ e = RankTwo.table 1) :
    Numbering C where
  label := e
  unit := ((RankTwo.table_laws 1).simple_labels ℂ e h).1
  square := by rw [h]; decide

/-- Transport the numbering without changing the entries of the table. -/
def map {D : Type*} [CategoryTheory.Category.{w} D] [FusionCategory ℂ D]
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ] : Numbering D :=
  .ofTable _ ((categoryTable_of_equivalence E N.label).trans N.table)

theorem generator_map {D : Type*} [CategoryTheory.Category.{w} D] [FusionCategory ℂ D]
    (M : Numbering D) (E : C ≌ D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ] :
    M.label 1 = SimpleClass.mapEquivalence E.functor (N.label 1) := by
  rw [Subsingleton.elim M (N.map E)]
  rfl

end Numbering
end Fibonacci

namespace RankTwo
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The unit and the generator provide the intrinsic rank-two numbering. -/
def Presentation.numbering [Fintype (SimpleClass C)] (P : Presentation ℂ C) :
    Fin 2 ≃ SimpleClass C where
  toFun := ![fusionUnitClass ℂ,P.x]
  invFun := fun i => if i = P.x then 1 else 0
  left_inv := by intro i; fin_cases i <;> simp [P.ne_unit.symm]
  right_inv := by intro i; rcases P.labels i with h|h <;> simp [h,P.ne_unit.symm]

theorem Presentation.numbering_table [Fintype (SimpleClass C)] (P : Presentation ℂ C) :
    categoryTable ℂ P.numbering = table P.n :=
  (category_table_normal_form ℂ P.numbering rfl).trans (congrArg table P.nonunit_multiplicity)

/-- Read the Fibonacci fusion table from a based rank-two presentation. -/
def Presentation.fibonacciNumbering [Fintype (SimpleClass C)]
    (P : Presentation ℂ C) (o : P.n = 1) : Fibonacci.Numbering C :=
  .ofTable P.numbering (P.numbering_table.trans (congrArg table o))

theorem nonpointed_iff_fibonacci (hr : Nat.card (SimpleClass C) = 2) :
    ¬ IsPointedTensorCategory (C := C) ↔ Nonempty (Fibonacci.Numbering C) := by
  let := SimpleClass.fintype ℂ C
  have r := Nat.card_eq_fintype_card.symm.trans hr
  refine ⟨fun np => ?_, fun ⟨N⟩ => N.nonpointed⟩
  obtain ⟨P⟩ := nonempty_presentation ℂ C r
  exact ⟨P.fibonacciNumbering ((Nat.le_one_iff_eq_zero_or_eq_one.mp (P.coefficient_le_one r)).resolve_left
    (fun h => np (P.pointed_of_zero h)))⟩

end RankTwo

namespace Fibonacci

/-- The ordinary Fibonacci model with its vacuum and τ. -/
def standard : Numbering Category :=
  .ofTable _ RankTwo.fibonacci_categoryTable

theorem not_pointed : ¬ IsPointedTensorCategory (C := Category) := standard.nonpointed

end Fibonacci
end CatLib
