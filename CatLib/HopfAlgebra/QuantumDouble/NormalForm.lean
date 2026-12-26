/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:21:40 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.QuantumDouble.InducedTest
public import CatLib.HopfAlgebra.QuantumDouble.DualMap
public import CatLib.HopfAlgebra.QuantumDouble.CanonicalConvolution

/-! # Ordered products form a basis of the quantum double (EGNO 7.14.8 i)

Pairing the ordered product with the induced cofree module gives the
perfect pairing of the two tensor factors. This proves both independence
and spanning directly in the reconstructed Hopf algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory WithConv FiniteModuleRep CentralEnd
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
local notation "B" => cofree k H
local notation "D" => WithConv (Module.Dual k H)

/-- The matrix coefficient on the induced cofree module of an ordered
product is a perfect pairing. Every other endomorphism has the same
coefficient as a unique such product. -/
theorem ordered_bijective : Function.Bijective (ordered k H) := by
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := H)
  choose E ev bij using fun V : C => exists_end k V
  let P := ofBijective E ev bij
  let Z := centralInductionObj P B
  let p := endCounit P B
  let e := LinearEquiv.ofBijective (testVector k H Z p) (testVector_bijective k H P)
  let q (a : reconstructed k H) : Module.Dual k Z.1.V :=
    cofreeCounit k H ∘ₗ p.hom.hom ∘ₗ (a.asHom.app Z).hom
  have eq (s : H ⊗[k] D) (z : Z.1.V) :
      q (ordered k H s) z = orderedPair k H s (e z) :=
    orderedPair_testVector k H Z p s z
  constructor
  · intro s t h
    apply (orderedPair k H).injective
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← eq, ← eq, h]
  · intro a
    obtain ⟨s, hs⟩ := (orderedPair k H).surjective ((q a).comp e.symm.toLinearMap)
    refine ⟨s, induced_ext k H P fun z => ?_⟩
    change q (ordered k H s) z = q a z
    rw [eq, hs]
    exact congrArg (q a) (e.symm_apply_apply z)

/-- EGNO 7.14.8(i). The inverse gives the unique normal form with H first. -/
def orderedEquiv : H ⊗[k] D ≃ₗ[k] reconstructed k H :=
  LinearEquiv.ofBijective _ (ordered_bijective k H)

@[simp] theorem orderedEquiv_tmul (a : H) (φ : D) :
    orderedEquiv k H (a ⊗ₜ[k] φ) = ofAlgebra k H a * ofDual k H φ := rfl

/-- In particular the dimension is the square of the dimension of H. -/
theorem finrank_reconstructed :
    Module.finrank k (reconstructed k H) = Module.finrank k H ^ 2 := by
  rw [← (orderedEquiv k H).finrank_eq, Module.finrank_tensorProduct,
    (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq, Subspace.dual_finrank_eq, pow_two]

/-- The copy of H is a subalgebra. Evaluate the other factor at 1. -/
theorem ofAlgebra_injective : Function.Injective (ofAlgebra k H) := by
  intro a b h
  have e : a ⊗ₜ[k] (1 : D) = b ⊗ₜ[k] (1 : D) := by
    apply (ordered_bijective k H).injective
    rw [ordered_eq_mul, ordered_eq_mul, h]
  have e' := congrArg (eval k H 1) e
  change Coalgebra.counit (R := k) (1 : H) • a = Coalgebra.counit (R := k) (1 : H) • b at e'
  simpa using e'

/-- The dual is likewise a subalgebra. Apply the counit in the first factor. -/
theorem ofDual_injective : Function.Injective (ofDual k H) := by
  intro f g h
  have e : (1 : H) ⊗ₜ[k] f = (1 : H) ⊗ₜ[k] g := by
    apply (ordered_bijective k H).injective
    rw [ordered_eq_mul, ordered_eq_mul, h]
  have e' := congrArg (contract k H D (Coalgebra.counit (R := k))) e
  simpa using e'

end CatLib.QuantumDouble
