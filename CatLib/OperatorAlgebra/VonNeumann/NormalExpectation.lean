/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.VonNeumann.Expectation

@[expose] public section
/-! # Normality of a conditional expectation on the ambient operator space -/

namespace CatLib.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `E` is normal on `M`: whenever a nonempty upward directed subset `s` of `M` has a least upper
bound `x` among the bounded operators (Loewner order), `E x` is the least upper bound of the image
of `s` under `E`.

See more: standard textbooks -/
def IsNormalOn (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ s : Set (H →L[ℂ] H), s ⊆ M → s.Nonempty → DirectedOn (· ≤ ·) s →
    ∀ x, IsLUB s x → IsLUB (E '' s) (E x)

end CatLib.Subfactor
