/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Center.Pairing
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

section Adjunction

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X) [RigidCategory C]

/-- The unit of the induction, as a morphism into the underlying object of the induction in the
Drinfeld centre. -/
noncomputable def inductionCenterUnit :
    V ⟶ (Center.forget C).obj (inductionCenter X' V h) :=
  inductionUnit X' V h

/-- Every morphism of `C` from `V` to the underlying object of an object `T` of the Drinfeld
centre is the restriction along the unit of a morphism of the centre out of the induction of
`V`. -/
theorem exists_inductionCenter_hom {T : Center C}
    (φ : V ⟶ (Center.forget C).obj T) :
    ∃ Ψ : inductionCenter X' V h ⟶ T,
      inductionCenterUnit X' V h ≫ (Center.forget C).map Ψ = φ :=
  ⟨(inductionHomEquiv X' h T).symm φ, (inductionHomEquiv X' h T).apply_symm_apply φ⟩

end Adjunction

end CenterInduction
