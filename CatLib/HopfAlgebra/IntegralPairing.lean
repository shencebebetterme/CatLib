/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:16:48 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CharacterCover
public import CatLib.HopfAlgebra.QuantumDouble.AntipodeCoalgebra

/-! # Integrals of a finite-dimensional Hopf algebra and its dual

The dual of the projective cover of the unit contains the unit, and is
itself the projective cover of a simple. By the cyclic section construction
of §6.5 this gives an invariant vector in the regular module. This proof
needs neither algebraic closure nor a restriction on the characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing

open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "ε" => Bialgebra.counitAlgHom k H

open CategoryTheory MonoidalCategory FiniteModuleRep

/-- The augmentation of the convolution algebra is evaluation at the unit.
The coproduct on the dual plays no role in this definition. -/
def dualCounit : D →ₐ[k] k :=
  letI := QuantumDouble.dualCopHopfAlgebra k H
  Bialgebra.counitAlgHom k D

@[simp] theorem dualCounit_apply (f : D) : dualCounit k H f = f.ofConv 1 := rfl

private theorem hom_from_unit {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {P : C} (p : P ⟶ 𝟙_ C) [Epi p] : ∃ u : 𝟙_ C ⟶ (Pᘁ : C), u ≠ 0 := by
  have := RingCategory.simpleUnit (C := C) k
  let e : (P ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ (Pᘁ : C)) :=
    Linear.homCongr k (λ_ P).symm (Iso.refl _) ≪≫ₗ
      tensorRightHomLinearEquiv k (𝟙_ C) P (Pᘁ) (𝟙_ C) ≪≫ₗ
        Linear.homCongr k (Iso.refl _) (λ_ (Pᘁ))
  exact ⟨e p, (map_ne_zero_iff e e.injective).mpr
    (fun z => Simple.not_isZero _ (Limits.IsZero.of_epi_eq_zero p z))⟩

/-- Every finite-dimensional Hopf algebra has a nonzero left integral. -/
theorem exists_leftIntegral : ∃ I ∈ leftIntegrals ε, I ≠ 0 := by
  let := finiteTensorCategory (finite_antipode_bijective k H)
  obtain ⟨T, sT, P, p, q, hp, hq⟩ := exists_distinguishedObject k (FiniteModuleRep k H)
  have := hp.epi
  obtain ⟨u, hu⟩ := hom_from_unit k p
  obtain ⟨v, hv⟩ := exists_vector_of_ne_zero hu
  obtain ⟨r, j, hj, hr⟩ := exists_cyclic_section hq
  refine ⟨j (u.hom.hom v), ?_, ?_⟩
  · intro a
    rw [← hj, ← u.comm]
    change j (u.hom.hom (ε a • v)) = _
    rw [map_smul, map_smul]
  · intro z
    have eq := hr (u.hom.hom v)
    rw [z, map_zero] at eq
    exact hv eq.symm

/-- The same argument applied to the dual with reversed coproduct. Its
multiplication and counit are those of the usual convolution algebra. -/
theorem exists_dual_leftIntegral : ∃ L ∈ leftIntegrals (dualCounit k H), L ≠ 0 := by
  let := QuantumDouble.dualCopHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  exact exists_leftIntegral k D

end CatLib.IntegralPairing
