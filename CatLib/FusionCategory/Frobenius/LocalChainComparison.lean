/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:29:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalChainGrowth

/-! # Comparing the local and adjoint subcategories (Proposition 11.1) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem local_tensor (X : C) : IsTensorSubcategory (localSubcategory X) := generated_tensor _

theorem local_congr {X Y : C} (e : X ≅ Y) :
    localSubcategory X = localSubcategory Y := generated_congr (e ⊗ᵢ (dualIso e).symm)

theorem local_le_adjoint (X : C) [Simple X] :
    localSubcategory X ≤ adjointSubcategory (generated X) :=
  generated_le (adjoint_tensor X) (adjoint_mem (mem_generated X))

theorem dual_local_le_iff (X : C) :
    localSubcategory (Xᘁ : C) ≤ localSubcategory X ↔ localSubcategory X ((Xᘁ : C) ⊗ X) := by
  obtain ⟨d⟩ := semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X
  have hp := local_tensor X
  constructor
  · exact fun h => hp.of_iso (whiskerLeftIso (Xᘁ : C) d.symm) (h _ (mem_generated _))
  · exact fun h => generated_le hp (hp.of_iso (whiskerLeftIso (Xᘁ : C) d) h)

/-- Transport from the opposite local category uses just the product
(XX*)(XX*) and the isomorphism X ≅ X**. -/
theorem opposite_step (X : C) [Simple X] :
    localSubcategory (Xᘁ : C) ≤ preimage X (localSubcategory X) := by
  obtain ⟨d⟩ := semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X
  have hp := local_tensor X
  have h : localSubcategory X (X ⊗ Xᘁ) := mem_generated _
  refine transport hp h ?_
  exact hp.of_iso (α_ X (Xᘁ : C) (X ⊗ Xᘁ) ≪≫ whiskerLeftIso X
    ((α_ (Xᘁ : C) X (Xᘁ : C)).symm ≪≫
      whiskerRightIso (whiskerLeftIso (Xᘁ : C) d) (Xᘁ : C))) (hp.tensor h h)

/-- Reverse an inclusion by iterating conjugation up to a positive
power containing the unit. No dimension comparison is needed. -/
theorem reverse_inclusion {P Q : ObjectProperty C} (hp : IsTensorSubcategory P)
    (hq : IsTensorSubcategory Q) {X : C} [Simple X]
    (le : Q ≤ P) (tr : P ≤ preimage X Q) : P ≤ Q := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨n,f,hf⟩ := exists_tensorPower_from_unit ℂ X
  let := mono_of_nonzero_from_simple hf
  let i := retractMono f
  have hs : P ≤ preimage X P := fun V hv => le _ (tr V hv)
  intro U hu
  have hnext := hq.of_iso (conjugateProduct X (tensorPowerObject X n) U).symm
    (tr _ (preimage_powers hp hs n U hu))
  exact hq.of_iso (unitConjugate U)
    (of_retract hq (retractTensor i (retractTensor (Retract.refl U) (retractDual i))) hnext)

theorem dual_mem_iff_eq (X : C) [Simple X] :
    localSubcategory X ((Xᘁ : C) ⊗ X) ↔ localSubcategory X = localSubcategory (Xᘁ : C) := by
  rw [← dual_local_le_iff]
  refine ⟨fun le => le_antisymm ?_ le,fun h => h.ge⟩
  let := simple_rightDual ℂ X
  obtain ⟨d⟩ := semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X
  apply reverse_inclusion (local_tensor X) (local_tensor (Xᘁ : C)) le (X := Xᘁ)
  have h := opposite_step (Xᘁ : C)
  rw [← local_congr d] at h
  exact h

theorem local_eq_adjoint_iff (X : C) [Simple X] :
    localSubcategory X = adjointSubcategory (generated X) ↔ localSubcategory X ((Xᘁ : C) ⊗ X) := by
  constructor
  · intro h
    let := simple_rightDual ℂ X
    obtain ⟨d⟩ := semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X
    rw [h]
    exact (adjoint_tensor X).of_iso (whiskerLeftIso (Xᘁ : C) d.symm)
      (adjoint_mem ((generated_tensor X).dual (mem_generated X)).2)
  · intro h
    have hs := opposite_step X
    rw [← (dual_mem_iff_eq X).mp h] at hs
    exact le_antisymm (local_le_adjoint X) (adjoint_le (local_tensor X) hs)

/-- For a simple commuting with its dual the local and adjoint
subcategories coincide. -/
theorem local_eq_adjoint_of_commutes (X : C) [Simple X] (e : (X ⊗ Xᘁ) ≅ ((Xᘁ : C) ⊗ X)) :
    localSubcategory X = adjointSubcategory (generated X) :=
  (local_eq_adjoint_iff X).mpr ((local_tensor X).of_iso e (mem_generated _))

attribute [local instance 2000] RightRigidCategory.rightDual

/-- Express the dual of a power as a power of the chosen dual. -/
def powerDual (X : C) (k : ℕ) : (tensorPowerObject X k)ᘁ ≅ tensorPowerObject (Xᘁ : C) k := by
  induction k with
  | zero => exact FusionCenter.unitRightDual
  | succ k ih =>
    exact rightDualTensorIso X (tensorPowerObject X k) ≪≫
      (ih ⊗ᵢ (ρ_ (Xᘁ : C)).symm) ≪≫ powerCut (Xᘁ : C) k 1 (k+1) (Nat.add_comm 1 k)

/-- The expression for D_k exactly as written in the manuscript. -/
theorem chain_eq_generated (X : C) (k : ℕ) :
    chain X k = generated (tensorPowerObject X k ⊗ tensorPowerObject (Xᘁ : C) k) :=
  generated_congr (whiskerLeftIso _ (powerDual X k))

/-- Proposition 11.1. The chain is strictly increasing up to the first
adjoint term, and then constant. The last two clauses are (11.1). -/
theorem proposition111 (X : C) [Simple X] :
    (∃ N : ℕ, 1 ≤ N ∧
      (∀ k, 1 ≤ k → k < N → chain X k < chain X (k+1)) ∧
      (∀ k, N ≤ k → chain X k = adjointSubcategory (generated X))) ∧
    (localSubcategory X = adjointSubcategory (generated X) ↔
      localSubcategory X ((Xᘁ : C) ⊗ X)) ∧
    (localSubcategory X ((Xᘁ : C) ⊗ X) ↔ localSubcategory X = localSubcategory (Xᘁ : C)) :=
  ⟨chain_stabilizes X, local_eq_adjoint_iff X, dual_mem_iff_eq X⟩

end CatLib.Frobenius.LocalChain
