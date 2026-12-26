/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Functors between categories of comodules over the underlying vector spaces.
-/
public import CatLib.HopfAlgebra.Comodule.Tannaka.Corestriction
public import CatLib.HopfAlgebra.Comodule.Tannaka.MonoidalEndomorphism
public import CatLib.LinearAlgebra.TensorFunctionals

@[expose] public section
/-! # Functors over the forgetful functor are corestrictions -/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe u v w

noncomputable section

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [AddCommGroup A] [Module k A]
  [Coalgebra k A] [AddCommGroup B] [Module k B] [Coalgebra k B]

end Coalgebra

section Bialgebra

/-- The coefficient of a functional at the image of a vector under a map of comodules. -/
theorem coeffMap_hom {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A]
    [Coalgebra k A] {M N : FDComod k A} (g : M ⟶ N) (ξ : N →ₗ[k] k) (v : M) :
    coeffMap N ξ (Hom.toLinearMap g v) = coeffMap M (ξ ∘ₗ Hom.toLinearMap g) v := by
  rw [coeffMap_apply, coeffMap_apply, LinearMap.rTensor_comp, LinearMap.comp_apply,
    Hom.comm_apply]

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [Ring A] [Bialgebra k A]
  [Ring B] [Bialgebra k B]

end Bialgebra

end FDComod
