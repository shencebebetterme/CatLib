/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:48:34 +08:00
-/
import CatLib.TensorCategory.CoendReconstruction.RingFiberPair

noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib CatLib.MatrixCoefficient
open CatLib.FiniteRightComodule
open scoped ModuleCat

universe u
variable (k H : Type u) [Field k]

section Coalgebra
variable [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "U" => FiniteRightComodule.forget k H

-- The coend exists without assuming a small skeleton or finite-dimensional H.
example : HasCoend (bifunctor U) := hasCoend U

example : letI := hasCoend U
    Nonempty (Coend U ≃ₗc[k] H) := by
  let := hasCoend U
  exact ⟨coendEquiv k H⟩

example [HasCoend (bifunctor U)] (X : FiniteRightComodule k H)
    (φ : Module.Dual k X.obj) (x : X.obj) (f : WithConv (H →ₗ[k] k)) :
    f.ofConv (coendEquiv k H (coeff U X φ x)) = φ (f • x) :=
  coendEquiv_coeff k H f X φ x

end Coalgebra

section Bialgebra
variable [Ring H] [Bialgebra k H]
local notation "U" => FiniteRightComodule.forget k H

example : letI := hasCoend U
    Nonempty (Coend U ≃ₐc[k] H) := by
  let := hasCoend U
  exact ⟨coendBialgEquiv k H⟩

example (A : BialgCat.{u} k) : (RingFiberPair.comodules A).coendBialgebra ≅ A :=
  RingFiberPair.coendComodulesIso A

end Bialgebra

#print axioms MatrixCoefficient.exists_coeff
#print axioms FiniteRightComodule.essentiallySmall
#print axioms FiniteRightComodule.exists_smul
#print axioms FiniteRightComodule.dualAction_injective
#print axioms FiniteRightComodule.recoverCoeff_injective
#print axioms FiniteRightComodule.recoverCoeff_surjective
#print axioms FiniteRightComodule.coendEquiv
#print axioms FiniteRightComodule.recoverCoeff_eq
#print axioms FiniteRightComodule.coendBialgEquiv
#print axioms MatrixCoefficient.pushCoeff_bijective
#print axioms MatrixCoefficient.pushBialgEquiv
#print axioms RingFiberPair.coendBialgebra_congr
#print axioms RingFiberPair.coendComodulesIso
