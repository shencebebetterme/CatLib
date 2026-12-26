/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A homomorphism of bialgebras between Hopf algebras commutes with the antipodes.
-/
public import CatLib.HopfAlgebra.Antipode
public import Mathlib.RingTheory.Bialgebra.Hom

@[expose] public section
/-!
# Homomorphisms of bialgebras between Hopf algebras commute with the antipodes

Let `f : C → B` be a homomorphism of bialgebras between Hopf algebras.  For the convolution
product on linear maps `C → B`, the map `f ∘ S` is a left inverse of `f` and `S ∘ f` is a right
inverse of `f`, so the two are equal: `Hopf.bialgHom_antipode`.  So a homomorphism of
bialgebras between Hopf algebras is a homomorphism of Hopf algebras.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {R C B : Type*} [CommSemiring R] [Semiring C] [HopfAlgebra R C] [Semiring B]
  [HopfAlgebra R B]

/-- For a homomorphism of bialgebras `f` between Hopf algebras, `S ∘ f` is a right inverse of
`f` for the convolution product. -/
theorem toConv_mul_antipode_comp (f : C →ₐc[R] B) :
    toConv (f : C →ₐ[R] B).toLinearMap *
      toConv (antipode R ∘ₗ (f : C →ₐ[R] B).toLinearMap) = 1 := by
  ext c
  rw [(ℛ R c).convMul_apply]
  have h := sum_mul_antipode_eq_algebraMap_counit ((ℛ R c).induced f)
  rw [CoalgHomClass.counit_comp_apply] at h
  simpa [LinearMap.convOne_def] using h

/-- A homomorphism of bialgebras between Hopf algebras commutes with the antipodes. -/
theorem bialgHom_antipode (f : C →ₐc[R] B) (c : C) :
    f (antipode R c) = antipode R (f c) := by
  have h := left_inv_eq_right_inv (toConv_comp_antipode_mul (f : C →ₐ[R] B))
    (toConv_mul_antipode_comp f)
  exact congrArg (fun g : WithConv (C →ₗ[R] B) => g.ofConv c) h

end Hopf
