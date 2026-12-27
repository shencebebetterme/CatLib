/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Representations modulo ideals

The action on the quotient is defined without a basis. A basis, if
available, specializes to one for the quotient, even at non-prime ideals.
The quotient action is determined by equivariance of the projection.
-/

@[expose] public section
noncomputable section

open Module Submodule
variable {R M G ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Reduce a module basis coefficientwise. -/
def Module.Basis.modIdeal (b : Basis ι R M) (I : Ideal R) :
    Basis ι (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) :=
  (b.baseChange (R ⧸ I)).map ((TensorProduct.quotTensorEquivQuotSMul M I).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective)

@[simp]
theorem Module.Basis.modIdeal_apply (b : Basis ι R M) (I : Ideal R) (i : ι) :
    b.modIdeal I i = Submodule.Quotient.mk (b i) := by
  rw [modIdeal, Basis.map_apply, Basis.baseChange_apply]
  exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I (b i)

theorem Module.finite_quotient_smul_top [Module.Finite R M] (I : Ideal R)
    [Finite (R ⧸ I)] : Finite (M ⧸ I • (⊤ : Submodule R M)) :=
  have : Module.Finite (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  Module.finite_of_finite (R ⧸ I)

namespace Representation

variable [Monoid G] (ρ : Representation R G M) (I : Ideal R)

/-- Scalar reduction of a representation. -/
def modIdeal : Representation (R ⧸ I) G (M ⧸ I • (⊤ : Submodule R M)) where
  toFun g := (ρ.quotient (I • ⊤) (fun a => smul_top_le_comap_smul_top I (ρ a)) g).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective
  map_one' := LinearMap.ext fun x => by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (ρ 1 x) = Submodule.Quotient.mk x
    rw [map_one, Module.End.one_apply]
  map_mul' g h := LinearMap.ext fun x => by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (ρ (g * h) x) = Submodule.Quotient.mk (ρ g (ρ h x))
    rw [map_mul, Module.End.mul_apply]

@[simp]
theorem modIdeal_mk (g : G) (x : M) :
    ρ.modIdeal I g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := rfl

end Representation

namespace MonoidHom

variable [Group G] (ρ : G →* (M ≃ₗ[R] M)) (I : Ideal R)

def modIdeal : G →* ((M ⧸ I • (⊤ : Submodule R M)) ≃ₗ[R ⧸ I]
    (M ⧸ I • (⊤ : Submodule R M))) :=
  let σ : Representation R G M :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp (σ.modIdeal I).toHomUnits

@[simp]
theorem modIdeal_mk (g : G) (x : M) :
    ρ.modIdeal I g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := rfl

theorem modIdeal_unique (σ : G →* ((M ⧸ I • (⊤ : Submodule R M)) ≃ₗ[R ⧸ I]
    (M ⧸ I • (⊤ : Submodule R M))))
    (h : ∀ g x, σ g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x)) :
    σ = ρ.modIdeal I := by
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact h g x

end MonoidHom
