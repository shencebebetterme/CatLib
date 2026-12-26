/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The dual of an induced object of the Drinfeld centre.
-/
public import CatLib.TensorCategory.Center.Averaging.Induction
public import CatLib.TensorCategory.Center.Dual
public import CatLib.TensorCategory.Center.Forget
public import CatLib.FusionCategory.Dimension.SquaredNorm.Twist

@[expose] public section
/-! # The dual of an induced object -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

open CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section CenterPairing

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [HasBiproduct (summand X X' V)]
  [HasBiproduct (summand X X' V')]
variable (h : IsSplitSemisimple k X) [RigidCategory C]
variable (dR : ι → k) (hR : ∀ l, rightTrace (X l) (X' l) (𝟙 _) = dR l • 𝟙 _)
  (hdR : ∀ l, dR l ≠ 0)

omit [∀ i, ExactPairing (X' i) (X i)] [ExactPairing V V'] [HasBiproduct (summand X X' V')] in
/-- The induction of `V` as an object of the Drinfeld centre. -/
noncomputable abbrev inductionCenter : DrinfeldCenter C :=
  induction X' V h

end CenterPairing

end CenterInduction
