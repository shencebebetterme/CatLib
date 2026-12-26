/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.DrinfeldCenter.
-/
module
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
/-! # The Drinfeld centre of a monoidal category, with its linear structure -/

noncomputable section

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

section Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

section

attribute [local instance] centerPreadditive centerLinear

/-- A finite sum of morphisms of Mathlib's `Center C` has the sum of the underlying morphisms
as its underlying morphism. -/
theorem center_sum_f {X Y : Center C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).f = ∑ i ∈ s, (f i).f :=
  (DrinfeldCenter.forget C).map_sum (X := X) (Y := Y) f s

end

end Center

end CatLib.TensorCategory
