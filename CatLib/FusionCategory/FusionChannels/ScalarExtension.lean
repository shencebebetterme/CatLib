/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:29:16 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Associator

/-! # Scalar extension of recoupling matrices

The inverse of an orthogonal recoupling matrix is its transpose. Both
orthogonality and the pentagon are polynomial identities, so any field
homomorphism transports the associator without a conjugation hypothesis.
-/

@[expose] public section
namespace CatLib.FusionChannels.Recoupling
variable {I k K : Type} [Fintype I] [DecidableEq I] [Field k] [Field K] {N : FusionChannels I}

/-- Transport the recoupling symbols along a field homomorphism. -/
def map (A : N.Recoupling k) (σ : k →+* K) : N.Recoupling K where
  F a b c d x y := σ (A.F a b c d x y)
  supported a b c d x y h := A.supported _ _ _ _ _ _ (fun e => h (e ▸ map_zero σ))
  rows a b c d x y := by
    simpa only [map_sum, map_mul, apply_ite σ, map_zero, map_one] using
      congrArg σ (A.rows a b c d x y)
  columns a b c d x y := by
    simpa only [map_sum, map_mul, apply_ite σ, map_zero, map_one] using
      congrArg σ (A.columns a b c d x y)
  triangle a b d h := by rw [A.triangle _ _ _ h, map_one]
  pentagon a b c d e x p z t := by
    simpa only [map_sum, map_mul] using congrArg σ (A.pentagon a b c d e x p z t)

end CatLib.FusionChannels.Recoupling
