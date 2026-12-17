/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:42:33 +08:00
-/
module

public import CatLib.LinearAlgebra.TateLattices
public import CatLib.LieTheory.CharacterSplitting
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # The relative determinant line and its infinitesimal character -/

@[expose] public section
namespace CatLib.ConformalBlocks

open scoped TensorProduct
open Module
attribute [local instance] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The proposed one-dimensional target of the semi-infinite wedge coinvariants. -/
abbrev colatticeDeterminant (X U : Submodule K V) :=
  Dual K (⋀[K]^(finrank K ↥(X ⊓ U)) ↥(X ⊓ U)) ⊗[K]
    (⋀[K]^(finrank K (V ⧸ (X ⊔ U))) (V ⧸ (X ⊔ U)))

/-- The two halves of the colattice condition make the full tensor of the
dual intersection determinant and the quotient determinant a line. -/
theorem colatticeDeterminant_finrank (X U : Submodule K V) (h : CatLib.IsColatticeAt X U) :
    finrank K (colatticeDeterminant X U) = 1 := by
  have : FiniteDimensional K ↥(X ⊓ U) := Module.Finite.of_fg h.1
  have : FiniteDimensional K (V ⧸ (X ⊔ U)) := h.2
  simp [colatticeDeterminant, exteriorPower.finrank_eq]

variable {E L : Type*} [LieRing E] [LieAlgebra K E] [LieRing L] [LieAlgebra K L]
variable (D : Type*) [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [LieRingModule E D] [LieModule K E D]

/-- The infinitesimal line character is constructed from the action by trace. -/
noncomputable def determinantCharacter : E →ₗ[K] K :=
  (LinearMap.trace K D).comp (LieModule.toEnd K E D : E →ₗ⁅K⁆ Module.End K D).toLinearMap

omit [FiniteDimensional K D] in
theorem determinantCharacter_bracket (x y : E) : determinantCharacter D ⁅x,y⁆ = (0 : K) := by
  change LinearMap.trace K D (LieModule.toEnd K E D ⁅x,y⁆) = 0
  rw [LieHom.map_lie, LinearMap.trace_lie]

/-- With central scalar c on a one-dimensional representation, the trace
character takes the actual value c on the central generator. -/
theorem determinantCharacter_scalar (hD : finrank K D = 1) (z : E) (c : K)
    (hz : ∀ v : D, ⁅z,v⁆ = c • v) : determinantCharacter D z = c := by
  have h : LieModule.toEnd K E D z = c • LinearMap.id := LinearMap.ext hz
  change LinearMap.trace K D (LieModule.toEnd K E D z) = c
  rw [h, map_smul, LinearMap.trace_id, hD]
  simp

/-- Transport an exterior power along an isomorphism over a field. -/
noncomputable def exteriorEquiv {P Q : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
      (n : ℕ) (e : P ≃ₗ[K] Q) : (⋀[K]^n P) ≃ₗ[K] (⋀[K]^n Q) :=
    LinearEquiv.ofBijective (exteriorPower.map n e.toLinearMap)
      ⟨exteriorPower.map_injective_field e.injective, exteriorPower.map_surjective e.surjective⟩

/-- Isomorphisms of the even and odd cohomology spaces carry their alternating
tensor of determinant lines to that of the target. The exterior degrees are the
source ranks, which are also the target ranks by the given equivalences. -/
noncomputable def gradedDeterminantEquiv {ι κ : Type*}
    {A A' : ι → Type*} {B B' : κ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, AddCommGroup (A' i)] [∀ i, Module K (A' i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] [∀ i, AddCommGroup (B' i)] [∀ i, Module K (B' i)]
    (f : ∀ i, A i ≃ₗ[K] A' i) (g : ∀ i, B i ≃ₗ[K] B' i) :
    ((⨂[K] i, ⋀[K]^(finrank K (A i)) (A i)) ⊗[K] Dual K (⨂[K] i, ⋀[K]^(finrank K (B i)) (B i))) ≃ₗ[K]
    ((⨂[K] i, ⋀[K]^(finrank K (A i)) (A' i)) ⊗[K] Dual K (⨂[K] i, ⋀[K]^(finrank K (B i)) (B' i))) := by
  exact TensorProduct.congr (PiTensorProduct.congr (fun i ↦ exteriorEquiv _ (f i)))
    (PiTensorProduct.congr (fun i ↦ exteriorEquiv _ (g i))).symm.dualMap

end CatLib.ConformalBlocks
