/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:14:35 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.FusionCategory.FusionMultiplicity.Unitary

/-! # Complex conjugation of orthonormal recoupling data -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Hilbert
open GradedHilbert
set_option backward.isDefEq.respectTransparency false

/-- The identity and complex conjugation as two specializations of the
coefficient ring. The latter reverses every imaginary phase. -/
def conjugation : Bool → ℂ ≃+* ℂ
  | false => RingEquiv.refl ℂ
  | true => starRingAut

theorem conjugation_star (b : Bool) (z : ℂ) :
    star (conjugation b z) = conjugation b (star z) := by
  cases b <;> rfl

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (A : N.Recoupling ℂ)

/-- An orthonormal unitary realization for either of the complex
conjugate choices, with the original weights and channel labels. -/
def ofConjugateRecoupling (adj : ∀ a b c d (p q : Path I M),
    star (A.F a b c d p q) = A.G a b c d p q) (b : Bool) :
    UnitaryModel (A.map (conjugation b).toRingHom).Space :=
  ofOrthonormalRecoupling _ fun i j k l p q => by
    change star (conjugation b (A.F i j k l p q)) = conjugation b (A.G i j k l p q)
    rw [conjugation_star, adj]

end CatLib.FusionMultiplicity.Hilbert
