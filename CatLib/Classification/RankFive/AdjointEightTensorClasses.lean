/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:12:47 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEightTensor
public import CatLib.Classification.RankFour.FibonacciSquareForget
public import CatLib.FusionCategory.Grothendieck.ForgetRealization

/-! # The two tensor classes of the level-eight adjoint category

The two global dimensions are `15 ± 5 √5`. Both occur among the scalar
conjugates of the even SU(2) category. Forgetting the braiding identifies
the two opposite orientations in each of the two tensor classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open CategoryTheory FusionCenter FusionTable TensorCategory
open Fibonacci.Square (Dimension Twist dimensionOfTwist dimensionOfTwist_fiber)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

local notation "s₅" => (Real.sqrt 5 : ℂ)

abbrev TensorModel := Realization.{1,0,0} ℂ laws
abbrev tensorRel : Setoid TensorModel := Realization.tensorSetoid ℂ _
def tensorInvariant (M : TensorModel) : ℂ := globalDim ℂ M.C

/-- The actual global dimension, expressed in terms of one Fibonacci factor. -/
def ofFactor (d : Dimension) : ℂ := 10 * (d.val - 1)

theorem ofFactor_injective : Function.Injective ofFactor := by
  intro x y h
  exact Subtype.ext (sub_left_inj.mp (mul_left_cancel₀ (by norm_num : (10 : ℂ) ≠ 0) h))

theorem ofFactor_iff (z : ℂ) :
    z = 15 + 5 * s₅ ∨ z = 15 - 5 * s₅ ↔ ∃ d : Dimension, ofFactor d = z := by
  constructor
  · rintro (rfl|rfl)
    · exact ⟨⟨_,Or.inl rfl⟩,by simp only [ofFactor]; ring⟩
    · exact ⟨⟨_,Or.inr rfl⟩,by simp only [ofFactor]; ring⟩
  rintro ⟨d,rfl⟩
  rcases d.property with h|h
  · left
    rw [ofFactor,h]
    ring
  right
  rw [ofFactor,h]
  ring

theorem dimension_from_twist {A : Type*} [Category* A] [FusionCategory ℂ A] [BraidedCategory A]
    {e : Fin 5 ≃ SimpleClass A} (h : categoryTable ℂ e = table .adjointSU2Level8)
    (r : RibbonStructure A) :
    globalDim ℂ A = ofFactor (dimensionOfTwist ⟨twistScalar ℂ r (e 2),primitive h r⟩) := by
  rw [global_dimension h r]
  simp only [ofFactor,dimensionOfTwist]
  ring

/-- Both values occur, and the realizing categories are specified by scalar conjugation. -/
theorem model_dimension_iff (z : ℂ) :
    z = 15 + 5 * s₅ ∨ z = 15 - 5 * s₅ ↔
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, tensorInvariant (model σ.toRingEquiv).toRealization = z := by
  rw [ofFactor_iff]
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨⟨t,et⟩⟩ := (Nat.card_pos_iff.mp ((dimensionOfTwist_fiber d).symm ▸
      (show 0 < 2 by decide))).1
    obtain ⟨σ,p⟩ := realizes t.property
    let M := model σ.toRingEquiv
    have tw : (⟨twistScalar ℂ M.ribbon (M.labels 2),primitive M.table_eq M.ribbon⟩ : Twist) = t :=
      Subtype.ext p
    exact ⟨σ,(dimension_from_twist M.table_eq M.ribbon).trans
      (congrArg ofFactor ((congrArg dimensionOfTwist tw).trans et))⟩
  rintro ⟨σ,rfl⟩
  let M := model σ.toRingEquiv
  exact ⟨_,(dimension_from_twist M.table_eq M.ribbon).symm⟩

theorem tensor_classification :
    ClassifiedBy tensorRel tensorInvariant (fun z => z = 15 + 5 * s₅ ∨ z = 15 - 5 * s₅) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,p⟩ := (model_dimension_iff z).mp h
      exact ⟨_,p⟩
    rintro ⟨M,rfl⟩
    obtain ⟨b⟩ := admits_braiding M.table_eq
    obtain ⟨r⟩ := ribbon M.table_eq
    exact (ofFactor_iff _).mpr ⟨_,(dimension_from_twist M.table_eq r).symm⟩
  equiv_iff M N := (Realization.tensorSetoid_iff M N).trans (tensor_iff M.table_eq N.table_eq)

/-- The dimension parameter of the factor is equivalent to the allowed global dimension. -/
def factorEquiv : Dimension ≃ {z : ℂ // z = 15 + 5 * s₅ ∨ z = 15 - 5 * s₅} := by
  refine Equiv.ofBijective (fun d => ⟨_,(ofFactor_iff _).mpr ⟨d,rfl⟩⟩) ⟨?_,?_⟩
  · exact fun _ _ eq => ofFactor_injective (congrArg Subtype.val eq)
  intro z
  obtain ⟨d,eq⟩ := (ofFactor_iff _).mp z.property
  exact ⟨d,Subtype.ext eq⟩

/-- The tensor parameter is the intrinsic dimension of one exchanged factor. -/
def tensorClasses : Quotient tensorRel ≃ Dimension :=
  tensor_classification.classesEquiv.trans factorEquiv.symm

theorem card_tensor : Nat.card (Quotient tensorRel) = 2 :=
  (Nat.card_congr tensorClasses).trans Fibonacci.Square.card_dimension

abbrev forgetBraiding : Quotient braidedRel → Quotient tensorRel :=
  BraidedRealization.forgetBraiding ℂ laws

theorem forgetBraiding_labels (p : Quotient braidedRel) :
    tensorClasses (forgetBraiding p) = dimensionOfTwist (braided_classification.classesEquiv p) := by
  induction p using Quotient.inductionOn with
  | _ M =>
    unfold tensorClasses
    rw [Equiv.trans_apply,factorEquiv.symm_apply_eq]
    exact Subtype.ext (dimension_from_twist M.table_eq (canonicalRibbon M))

/-- Each of the two tensor forms admits two inequivalent braidings. -/
theorem card_braided_fiber (q : Quotient tensorRel) :
    Nat.card {p : Quotient braidedRel // forgetBraiding p = q} = 2 := by
  let e : {p : Quotient braidedRel // forgetBraiding p = q} ≃
      {t : Twist // dimensionOfTwist t = tensorClasses q} :=
    braided_classification.classesEquiv.subtypeEquiv (fun p => by
      rw [← tensorClasses.injective.eq_iff,forgetBraiding_labels])
  exact (Nat.card_congr e).trans (dimensionOfTwist_fiber _)

end CatLib.RankFive.AdjointEight
