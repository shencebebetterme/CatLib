/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:17:55 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Generators
public import CatLib.HopfAlgebra.FiniteModuleRep.Cofree

/-! # The pairing for ordered multiplication in the double

The dual of the right regular representation tests the first generator,
and the regular representation tests the half-braiding. The resulting
pairing is perfect before any dimension computation for the double.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory WithConv FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

/-- Cross-pair the factors, taking account of the inverse crossing. -/
def orderedPair : H ⊗[k] D ≃ₗ[k] Module.Dual k (H ⊗[k] Module.Dual k H) :=
  (TensorProduct.comm k H D).trans <|
    (TensorProduct.congr ((dualCopAntipode k H).trans (WithConv.linearEquiv k _))
      (Module.evalEquiv k H)).trans (TensorProduct.dualDistribEquiv k H (Module.Dual k H))

@[simp] theorem orderedPair_tmul (a : H) (φ : D) (x : H) (p : Module.Dual k H) :
    orderedPair k H (a ⊗ₜ[k] φ) (x ⊗ₜ[k] p) = (dualCopAntipode k H φ).ofConv x * p a := by
  simp [orderedPair, mul_comm]

variable (Z : Center (FiniteModuleRep k H)) (g : Z.1 ⟶ cofree k H)

/-- Contract the half-braiding at the regular representation against an
intertwiner to the dual right regular module. -/
def testVector : Z.1.V →ₗ[k] H ⊗[k] Module.Dual k H :=
  TensorProduct.map (LinearMap.id : H →ₗ[k] H) g.hom.hom ∘ₗ coaction k H Z

private theorem orderedPair_map (a : H) (φ : D) (t : H ⊗[k] Z.1.V) :
    cofreeCounit k H (g.hom.hom (Z.1.ρ a (contract k H Z.1.V (dualCopAntipode k H φ).ofConv t))) =
      orderedPair k H (a ⊗ₜ[k] φ) (TensorProduct.map LinearMap.id g.hom.hom t) := by
  induction t with
  | tmul x z =>
    rw [contract_tmul, map_smul, map_smul, map_smul, g.comm, TensorProduct.map_tmul]
    change _ • (show Module.Dual k H from g.hom.hom z) (1 * a) =
      orderedPair k H (a ⊗ₜ[k] φ) (x ⊗ₜ[k] (show Module.Dual k H from g.hom.hom z))
    rw [one_mul, orderedPair_tmul, smul_eq_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Evaluation of the ordered product against any coefficient. -/
theorem orderedPair_testVector (s : H ⊗[k] D) (z : Z.1.V) :
    cofreeCounit k H (g.hom.hom (((ordered k H s).asHom.app Z).hom z)) =
      orderedPair k H s (testVector k H Z g z) := by
  induction s with
  | tmul a φ => exact orderedPair_map k H Z g a φ (coaction k H Z z)
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply]
    change cofreeCounit k H (g.hom.hom ((((ordered k H x).asHom.app Z).hom z) +
      (((ordered k H y).asHom.app Z).hom z))) = _
    rw [map_add, map_add, hx, hy]

end CatLib.QuantumDouble
