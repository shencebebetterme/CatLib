/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:15:41 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Coefficients
public import CatLib.HopfAlgebra.QuantumDouble.Reconstruction
public import CatLib.HopfAlgebra.FiniteModuleRep.Fiber

/-! # The two families of generators in the reconstructed quantum double

Restriction from representations to central representations gives the
original algebra action. The dual generator is the matrix coefficient of
the half-braiding from EGNO §7.14.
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
local notation "C" => FiniteModuleRep k H

omit [FiniteDimensional k H] in
/-- Two elements are equal if their actions agree on all central representations. -/
theorem action_ext {a b : reconstructed k H}
    (eq : ∀ (Z : Center C) (z : Z.1.V), (a.asHom.app Z).hom z = (b.asHom.app Z).hom z) :
    a = b := by
  apply End.ext
  exact NatTrans.ext (funext fun Z => ModuleCat.hom_ext (LinearMap.ext (eq Z)))

/-- Restrict the action of H to objects with a half-braiding. -/
def ofAlgebra : H →ₐ[k] reconstructed k H :=
  let r : End (FiniteModuleRep.forget k H) →ₐ[k] reconstructed k H := {
    __ := ((Functor.whiskeringLeft (Center C) C (ModuleCat k)).obj (Center.forget C)).mapEnd _
    map_zero' := rfl
    map_add' _ _ := rfl
    commutes' r := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      rfl }
  r.comp (endAlgEquiv k H).toAlgHom

@[simp] theorem ofAlgebra_apply (a : H) (Z : Center C) (z : Z.1.V) :
    ((ofAlgebra k H a).asHom.app Z).hom z = Z.1.ρ a z := rfl

/-- Each dual operator commutes with morphisms in the center. -/
def ofDualLinear : D →ₗ[k] reconstructed k H where
  toFun φ := End.of {
    app Z := ModuleCat.ofHom (dualOperator k H Z φ)
    naturality := by
      intro Z W f
      exact ModuleCat.hom_ext (LinearMap.ext (dualOperator_naturality k H Z f φ)) }
  map_add' f g := by
    apply action_ext
    intro Z z
    exact LinearMap.congr_fun ((dualOperatorLinear k H Z).map_add f g) z
  map_smul' c f := by
    apply action_ext
    intro Z z
    exact LinearMap.congr_fun ((dualOperatorLinear k H Z).map_smul c f) z

@[simp] theorem ofDualLinear_apply (φ : D) (Z : Center C) (z : Z.1.V) :
    ((ofDualLinear k H φ).asHom.app Z).hom z = dualOperator k H Z φ z := rfl

/-- Ordered multiplication. Its bijectivity is the vector-space assertion in 7.14.8. -/
def ordered : H ⊗[k] D →ₗ[k] reconstructed k H :=
  LinearMap.mul' k (reconstructed k H) ∘ₗ
    TensorProduct.map (ofAlgebra k H).toLinearMap (ofDualLinear k H)

@[simp] theorem ordered_tmul (a : H) (φ : D) :
    ordered k H (a ⊗ₜ[k] φ) = ofAlgebra k H a * ofDualLinear k H φ := rfl

theorem ordered_apply (a : H) (φ : D) (Z : Center C) (z : Z.1.V) :
    ((ordered k H (a ⊗ₜ[k] φ)).asHom.app Z).hom z = Z.1.ρ a (dualOperator k H Z φ z) := rfl

end CatLib.QuantumDouble
