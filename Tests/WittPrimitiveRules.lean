/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:59:16 +08:00
-/
import CatLib.Models.SlTwo.EvenWittRule
import CatLib.Classification.RankFive.AdjointThreeWittRule
import CatLib.Models.SlTwo.OddField
import CatLib.FusionCategory.Witt.PrimitiveRelations

/-! # Recognition and generation for the adjoint and full fusion rules -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionCenter CatLib.Witt CatLib.SlTwo
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

section
variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D]
    (e : Fin (ℓ/2+1) ≃ SimpleClass C) (h : categoryTable k e = evenTable ℓ)
    (f : Fin (ℓ/2+1) ≃ SimpleClass D) (g : categoryTable k f = evenTable ℓ)
    (r : RibbonStructure C) (s : RibbonStructure D)
include odd pos h

example : IsMugerNondegenerate C ∧ Nonempty (Unique (RibbonStructure C)) ∧
    ∃! z, Nonempty (LinearBraidedEquivalence k C ((EvenWitt.primitiveRule odd pos).model k z).C) :=
  ⟨(EvenWitt.primitiveRule odd pos).nondegenerate_over k e h,
    (EvenWitt.primitiveRule odd pos).unique_ribbon k e h,
    (EvenWitt.primitiveRule odd pos).unique_form k e h⟩

include g in
example : TensorCategory.IsBraidedEquivalent k C D ↔
    twistScalar k r (e ⟨1,by omega⟩) = twistScalar k s (f ⟨1,by omega⟩) :=
  (EvenWitt.primitiveRule odd pos).braided_iff k e h r f g s

example (E : LinearBraidedEquivalence k C D) (X : C) :
    E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X) :=
  (EvenWitt.primitiveRule odd pos).preserves_twist k e h r s E X

end

open AdjointThreeFour in
example {X Y : Model k} (e : Fin 5 ≃ SimpleClass X.C) (h : categoryTable k e = rule)
    (r : RibbonStructure X.C) (f : Fin 5 ≃ SimpleClass Y.C) (g : categoryTable k f = rule)
    (s : RibbonStructure Y.C) :
    IsPrimitiveRoot (twistScalar k r (e 3)) 7 ∧ addOrderOf (classOf X) = 0 ∧
      (classOf X = -classOf Y ↔ twistScalar k r (e 3) = (twistScalar k s (f 3))⁻¹) :=
  ⟨WittFamily.primitiveRule.primitive k e h r,
    WittFamily.primitiveRule.order k (FusionTable.relabels_iff_exists_categoryTable.mpr ⟨e,h⟩),
    WittFamily.primitiveRule.class_neg_iff k e h r f g s⟩

open AdjointThreeFour in
example : Nonempty ((Fin 3 → ℤ) ≃+ ruleSubgroup k rule) ∧
    Nonempty ((Fin 3 → ℤ) ≃+ (ruleSubgroup k rule).map (SuperWitt.baseChange k)) :=
  ⟨⟨WittFamily.primitiveRule.finiteCoordinates k⟩,⟨WittFamily.primitiveRule.superCoordinates k⟩⟩

example : Nat.card {x : WittGroup k // ∃ X : Model k,
      RealizesRule (table 7) X ∧ classOf X = x} = 12 ∧
    Nat.card {x : SuperWittGroup k // ∃ X : Model k,
      RealizesRule (table 7) X ∧ SuperWitt.baseChange k (classOf X) = x} = 6 ∧
    Nonempty (((Fin 3 → ℤ) × ZMod 4) ≃+ ruleSubgroup k (table 7)) ∧
    Nonempty ((Fin 3 → ℤ) ≃+ (ruleSubgroup k (table 7)).map (SuperWitt.baseChange k)) :=
  ⟨OddWitt.card_witt_over k (ℓ:=7) (by decide) (by decide),
    OddWitt.card_super_over k (ℓ:=7) (by decide) (by decide),
    ⟨OddWitt.coordinatesOver k (ℓ:=7) (by decide) (by decide)⟩,
    ⟨OddWitt.superCoordinatesOver k (ℓ:=7) (by decide) (by decide)⟩⟩

open AdjointThreeFour in
example (L M : List (Model k)) (v w : List k) (h : List.Forall₂ (HasTwist rule 3) L v)
    (g : List.Forall₂ (HasTwist rule 3) M w) :
    (IsCompletelyAnisotropic k (Model.tensorList L).C ↔ v.Pairwise (fun z t => z ≠ t⁻¹)) ∧
    (classOf (Model.tensorList L) = classOf (Model.tensorList M) ↔
      ∀ z, twistMultiplicity v z = twistMultiplicity w z) ∧
    (SuperWitt.baseChange k (classOf (Model.tensorList L)) =
      SuperWitt.baseChange k (classOf (Model.tensorList M)) ↔
      ∀ z, twistMultiplicity v z = twistMultiplicity w z) :=
  ⟨WittFamily.primitiveRule.anisotropic_iff h,WittFamily.primitiveRule.products_eq_iff h g,
    WittFamily.primitiveRule.super_products_eq_iff h g⟩

#print axioms CatLib.Witt.PrimitiveRule.mixed_products_eq_iff
#print axioms CatLib.Witt.PrimitiveRule.anisotropic_iff
#print axioms CatLib.Witt.PrimitiveRule.classificationByTwist
#print axioms CatLib.Witt.PrimitiveRule.braided_iff
#print axioms CatLib.Witt.PrimitiveRule.class_neg_iff
#print axioms CatLib.AdjointThreeFour.WittFamily.primitiveRule
#print axioms CatLib.SlTwo.EvenWitt.primitiveRule
#print axioms CatLib.SlTwo.OddWitt.coordinatesOver
#print axioms CatLib.SlTwo.OddWitt.torsion_over_iff
