/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The dimension count for the Drinfeld centre without a pivotal structure.
-/
public import CatLib.TensorCategory.Center.Averaging.InductionDual
public import CatLib.FusionCategory.Dimension.SquaredNorm.Rescale

@[expose] public section
/-! # The dimension of the Drinfeld centre from the induction -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

open CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Forget

/-- The exact pairing of the underlying objects of an exact pairing of the Drinfeld centre: its
coevaluation and evaluation are the underlying morphisms. -/
@[instance_reducible]
noncomputable def forgetPairing (A B : DrinfeldCenter C) [ExactPairing A B] :
    ExactPairing ((DrinfeldCenter.forget C).obj A) ((DrinfeldCenter.forget C).obj B) where
  coevaluation' := (DrinfeldCenter.forget C).map (η_ A B)
  evaluation' := (DrinfeldCenter.forget C).map (ε_ A B)
  coevaluation_evaluation' := by
    have := congrArg (fun f => (DrinfeldCenter.forget C).map f)
      (ExactPairing.coevaluation_evaluation A B)
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
      DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_associator_inv,
      DrinfeldCenter.forget_map_rightUnitor_hom, DrinfeldCenter.forget_map_leftUnitor_inv]
      at this
    exact this
  evaluation_coevaluation' := by
    have := congrArg (fun f => (DrinfeldCenter.forget C).map f)
      (ExactPairing.evaluation_coevaluation A B)
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
      DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_associator_hom,
      DrinfeldCenter.forget_map_leftUnitor_hom, DrinfeldCenter.forget_map_rightUnitor_inv]
      at this
    exact this

attribute [local instance] forgetPairing

end Forget

section Adjunction

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X) [RigidCategory C]

/-- The unit of the induction, as a morphism into the underlying object of the induction in the
Drinfeld centre. -/
noncomputable def inductionCenterUnit :
    V ⟶ (DrinfeldCenter.forget C).obj (inductionCenter X' V h) :=
  inductionUnit X' V h

/-- Every morphism of `C` from `V` to the underlying object of an object `T` of the Drinfeld
centre is the restriction along the unit of a morphism of the centre out of the induction of
`V`. -/
theorem exists_inductionCenter_hom {T : DrinfeldCenter C}
    (φ : V ⟶ (DrinfeldCenter.forget C).obj T) :
    ∃ Ψ : inductionCenter X' V h ⟶ T,
      inductionCenterUnit X' V h ≫ (DrinfeldCenter.forget C).map Ψ = φ :=
  ⟨(inductionHomEquiv X' h T).symm φ, (inductionHomEquiv X' h T).apply_symm_apply φ⟩

end Adjunction

end CenterInduction
