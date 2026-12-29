/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:10:45 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Tensor
public import CatLib.Classification.Invariant
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.NumberTheory.PrimitiveRootCount
public import CatLib.NumberTheory.RootOfUnity.TwoPower

/-! # Four tensor categorifications of the rank-four S′ rule

The four primitive eighth roots distinguish actual complex fusion
categories. The criterion works with a prescribed identification of the
based ring and also after forgetting it.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime
open CategoryTheory TensorCategory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem primitive_iff {z : ℂ} : IsPrimitiveRoot z 8 ↔ z ^ 4 = -1 :=
  IsPrimitiveRoot.two_pow_iff 2

/-- The category with the indicated associator, labeled in catalogue order. -/
def model (z : Phase) : Realization.{1,0,0} ℂ laws :=
  Realization.ofTable ℂ laws (TensorModel z) (TensorModel.labels z) (TensorModel.table z)

/-- A distinguished realization at exp(πi/4). -/
def standard : Realization.{1,0,0} ℂ laws :=
  model ⟨_,primitive_iff.mp (Complex.isPrimitiveRoot_exp 8 (by decide))⟩

/-- The invariant does not depend on how the two generators are ordered. -/
def value (P : Realization ℂ laws) : ℂ := parameter P.labels P.table_eq

@[simp] theorem value_model (z : Phase) : value (model z) = z.val :=
  congrArg Subtype.val (parameter_model z)

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

/-- The only nonidentity symmetry of the table always lifts. A prescribed
matching of the four simples imposes no further condition on equivalence. -/
theorem based_iff (P : Categorification laws.basedRingData ℂ C)
    (Q : Categorification laws.basedRingData ℂ D) :
    P.BasedEquivalent Q ↔ IsTensorEquivalent ℂ C D := by
  constructor
  · rintro ⟨E,l,⟨m⟩,_⟩
    exact (isTensorEquivalent_iff _ _ _).mpr
      ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩
  · intro h
    exact tensor_labels P.indices (laws.marking_table P) Q.indices (laws.marking_table Q)
      ((tensor_iff _ _ _ _).mp h)

theorem tensor_classes :
    ClassifiedBy (Realization.tensorSetoid.{1,0,0} ℂ laws) value
      (fun z => IsPrimitiveRoot z 8) where
  exists_iff z := by
    constructor
    · intro h
      exact ⟨model ⟨z,primitive_iff.mp h⟩,value_model _⟩
    · rintro ⟨P,rfl⟩
      exact primitive_iff.mpr (parameter P.labels P.table_eq).property
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    ((tensor_iff P.labels P.table_eq Q.labels Q.table_eq).trans Subtype.ext_iff)

theorem tensor_count :
    Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ laws)) = 4 := by
  rw [Nat.card_congr tensor_classes.classesEquiv,Complex.natCard_isPrimitiveRoot]
  decide

end CatLib.RankFour.SPrime
