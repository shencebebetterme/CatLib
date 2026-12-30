/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:23:46 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Forms
public import CatLib.Classification.Invariant

/-! # Tensor equivalence classes of the rank-four Haagerup rule -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open FusionTable TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "L" => Model.haagerupH1.table_laws

open ModelDimension Polynomial
universe u v
local notation "R" => principal Model.haagerupH1
local notation "D" => (Model.haagerupH1.table.globalFPDim : ℂ)

/-- Each loop value solving the quadratic occurs on a genuine realization.
Equivalence of the underlying tensor categories is detected without a marking. -/
theorem loop_classification :
    ClassifiedBy (Realization.tensorSetoid.{u,v} ℂ L) loopScalar (fun a => a^2 = a+3) where
  exists_iff a := by
    refine ⟨fun h => ?_,fun ⟨P,t⟩ => t ▸ loopScalar_sq P⟩
    let p : Parameter := ⟨a,h⟩
    let P := representative p
    exact ⟨Realization.resize.{u,v} P,
      (loopScalar_of_equivalence _ P (Realization.resize_equivalent P)).trans
        (congrArg Parameter.a (parameter_representative p))⟩
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans (loopScalar_eq_iff P Q).symm

/-- The principal factor of the formal-codegree polynomial gives the same
classification as the loop. The complementary codegree three is unattainable. -/
theorem dimension_classification :
    ClassifiedBy (Realization.tensorSetoid.{u,v} ℂ L)
      (fun P => TensorCategory.globalDim ℂ P.C) (fun z => aeval z R = 0) where
  exists_iff z := by
    constructor
    · intro h
      let p := Parameter.ofDimension ⟨z,h⟩
      obtain ⟨P,t⟩ := (loop_classification.{u,v}.exists_iff p.a).mp p.sq
      refine ⟨P,?_⟩
      rw [global_dimension,t]
      exact congrArg Subtype.val (Parameter.dimensions.apply_symm_apply ⟨z,h⟩)
    · rintro ⟨P,rfl⟩
      rw [dimension_parameter]
      exact (parameter P).toDimension.property
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans (same_dimension_iff P Q).symm

def tensorClassesEquiv : Quotient (Realization.tensorSetoid.{u,v} ℂ L) ≃ Parameter :=
  dimension_classification.classesEquiv.trans Parameter.dimensions.symm

theorem tensorCount : Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ L)) = 2 :=
  (Nat.card_congr tensorClassesEquiv).trans Parameter.card

theorem dimensionFiberCount (z : ℂ) (h : aeval z R = 0) :
    Nat.card (Realization.DimensionFiber.{u,v} L z) = 1 := by
  obtain ⟨P,t⟩ := (dimension_classification.{u,v}.exists_iff z).mp h
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨Quotient.mk _ P,t⟩⟩⟩
  rintro ⟨⟨A⟩,a⟩ ⟨⟨B⟩,b⟩
  exact Subtype.ext ((dimension_classification.classOf_eq_iff A B).mpr (a.trans b.symm))

theorem pseudoUnitary_count :
    Nat.card (Realization.DimensionFiber.{u,v} L D) = 1 :=
  dimensionFiberCount _ (principal_perron .haagerupH1)

theorem pseudoUnitary_unique :
    ∃! q : Quotient (Realization.tensorSetoid.{u,v} ℂ L), Realization.classDimension q = D :=
  by
    have e (q : Quotient (Realization.tensorSetoid.{u,v} ℂ L)) :
        (dimension_classification.classesEquiv q).val = Realization.classDimension q := by
      obtain ⟨P⟩ := q
      rfl
    simpa only [e] using (dimension_classification.{u,v}.existsUnique_class_iff _).mp
      (principal_perron .haagerupH1)

end CatLib.RankFour.HaagerupH1
