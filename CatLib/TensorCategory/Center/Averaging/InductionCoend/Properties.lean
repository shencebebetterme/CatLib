/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Center.InductionCoend.
-/
module
/-
The induced object `⨁ᵢ X'ᵢ ⊗ V ⊗ Xᵢ` is a conjugation coend.
-/
public import CatLib.TensorCategory.Center.Averaging.ConjCoend.Properties
public import CatLib.TensorCategory.Center.Averaging.Induction.Properties
public import CatLib.TensorCategory.Center.Averaging.InductionCoend

@[expose] public section
/-! # The induced object is a conjugation coend -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable (V : C) {A W : C}

/-- Two half-braidings with the same components are equal. -/
theorem halfBraiding_ext {T : C} {b b' : HalfBraiding T}
    (hβ : ∀ U, (b.β U).hom = (b'.β U).hom) : b = b' := by
  cases b
  cases b'
  congr
  funext U
  exact Iso.ext (hβ U)

end Bend

section Coend

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

end Coend

end CenterInduction
