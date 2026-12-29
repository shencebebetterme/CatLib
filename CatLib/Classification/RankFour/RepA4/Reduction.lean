/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:32:49 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Central
public import CatLib.Classification.RankFour.RepA4.Marking
public import CatLib.Classification.RankFour.RepA4.Model
public import CatLib.FusionCategory.Pointed.Braided.PrimeReduction
import CatLib.FusionCategory.Grading.PrimeSquare
import CatLib.FusionCategory.Grading.TambaraYamagamiModularization

/-! # Reduction of every braided realization of the A₄ rule

The transparent representation category has index four. Its quotient is
integral and therefore pointed. Every nonunit degree is free under the
induced action, because every simple outside the kernel has dimension
three. Identifying this action and its self-braiding yields an actual
braided equivalence to one of the two equivariantizations.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false

open CategoricalGroupAction Deequivariantization ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000
local notation "T" => RankFour.Model.repA4.table

theorem marks : IsometricAction.MarksFreeActions triality := by
  intro A a fin ρ Q card free iso
  obtain ⟨f,hf⟩ := marked_plane ρ (card.trans Shape.kleinFour.card) free
  obtain ⟨b,hb⟩ := marked_form ρ Q iso f hf
  exact ⟨b,f,hb,hf⟩

theorem natCard_three : Nat.card Three = 3 := Nat.card_eq_fintype_card.trans card_three

theorem prime : (Nat.card Three).Prime := by rw [natCard_three]; decide

universe v u
variable {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
include h

theorem mass [Fintype (SimpleClass C)] : (invertibles ℂ C).fpDim = Nat.card Three := by
  rw [pointed_mass h,natCard_three]
  norm_num

theorem quotient_mass : fusionGlobalFPDim (C := C) ℂ / Nat.card Three = Nat.card Klein := by
  rw [total h,natCard_three,show Nat.card Klein = 4 from Shape.kleinFour.card]
  norm_num

theorem noninvertible_dimension (i : SimpleClass C) (n : ¬ IsTensorInvertible i.rep) :
    fusionFPDim ℂ i.rep = Nat.card Three := by
  have eq := of_not_not (fun ne => n ((invertible_iff h i).mpr ne))
  rw [eq,fpDim h,natCard_three]
  rfl

theorem quotient_pointed {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    (J : C ⥤ D) [J.Braided] [J.Additive] (dom : IsDominant J)
    (d : fusionGlobalFPDim (C := D) ℂ = Nat.card Klein) : IsPointedTensorCategory (C := D) := by
  let := SimpleClass.fintype ℂ D
  apply FusionGrading.pointed_of_integral_prime_square Nat.prime_two _
    ((integral_iff_of_dominant ℂ J dom).mp (integral h))
  rw [d,show Nat.card Klein = 4 from Shape.kleinFour.card]
  norm_num

/-- The same identification works for every choice of the transparent
quotient, including arbitrary choices of its regular algebra. -/
theorem quotient_model {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    {J : C ⥤ D} [J.Braided] [J.Additive] (dom : IsDominant J) (r : Recovered ℂ Three J)
    (ker : ∀ i : SimpleClass C, IsTensorInvertible i.rep → IsSumOfTensorUnits (J.obj i.rep))
    (d : fusionGlobalFPDim (C := D) ℂ = 4) :
    ∃ b, Nonempty (LinearBraidedEquivalence ℂ D (Plane b)) ∧
      Nonempty (LinearBraidedEquivalence ℂ C (Model b)) := by
  have hd : fusionGlobalFPDim (C := D) ℂ = Nat.card Klein := by
    rw [d,show Nat.card Klein = 4 from Shape.kleinFour.card]
    norm_num
  exact IsometricAction.quotient_model triality (noninvertible_dimension h) dom r ker hd
    (quotient_pointed h J dom hd) marks

/-- Simultaneously identify the original braided category and its
de-equivariantization by the transparent pointed part. -/
theorem reduction :
    ∃ (b : Bool) (D : Type (max u v)) (_ : Category.{v} D) (_ : BraidedFusionCategory ℂ D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear ℂ) (_ : J.Faithful),
      IsDominant J ∧ Recovered ℂ Three J ∧
      (∀ X, pointedSubcategory X → IsSumOfTensorUnits (J.obj X)) ∧
      Nonempty (LinearBraidedEquivalence ℂ D (Plane b)) ∧
      Nonempty (LinearBraidedEquivalence ℂ C (Model b)) := by
  let := SimpleClass.fintype ℂ C
  exact IsometricAction.prime_reduction triality (noninvertible_dimension h)
    prime (transparent h) (pointed_tannakian h) (mass h) (quotient_mass h)
    (fun J _ _ => quotient_pointed h J) marks

theorem braided_model : ∃ b, Nonempty (LinearBraidedEquivalence ℂ C (Model b)) := by
  obtain ⟨b,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := reduction h
  exact ⟨b,q⟩

end CatLib.RankFour.RepA4
