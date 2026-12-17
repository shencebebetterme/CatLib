/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:28:02 +08:00
-/
module

public import CatLib.Modular.WZW.RootSwap
public import CatLib.HopfAlgebra.Quantum.RootFactorLegs

/-! # Cartan factors on three weight modules

The torus in the middle of a root factor acting in the outer two
positions cancels exactly the extra phase from moving the third weight.
Both identities hold separately at each simple root.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ) (i : Fin t.rank)
local notation "D" => t.quantumDatum k
local notation "L" => Fin t.rank → ℤ
local notation "R₊" => displacement (D) Half.pos i
local notation "R₋" => displacement (D) Half.neg i
local notation "χ" => t.cartanPhase k

private theorem phase_forward (a b c : L) (r : ℕ) :
    χ (R₋ r) b * χ (a + R₊ r) (b + c) = χ a b * χ (a + R₊ r) c := by
  rw [cartanPhase_add_right, ← mul_assoc, cartanPhase_add_left,
    mul_left_comm, opposite_phase, mul_one]

private theorem phase_reverse (a b c : L) (r : ℕ) :
    χ (R₊ r) b * χ (a + b) (c + R₋ r) = χ b c * χ a (c + R₋ r) := by
  rw [cartanPhase_add_left, mul_comm (χ a _), ← mul_assoc, cartanPhase_add_right,
    mul_left_comm, t.cartanPhase_symm k b (R₋ r), mul_comm (χ (R₊ r) b), opposite_phase,
    mul_one]

variable {X Y : t.WeightModules k}

theorem cartanSwap_homogeneous {a b : L} {x : X.obj.V} {y : Y.obj.V}
    (hx : ∀ j, X.p.basis.repr x j ≠ 0 → X.p.degree j = a)
    (hy : ∀ l, Y.p.basis.repr y l ≠ 0 → Y.p.degree l = b) :
    t.cartanSwap k X Y (x ⊗ₜ[ℂ] y) = χ a b • (y ⊗ₜ[ℂ] x) := by
  rw [cartanSwap, LinearEquiv.trans_apply,
    t.cartanFactor_homogeneous k (X := X) (Y := Y) hx hy, map_smul, TensorProduct.comm_tmul]

private theorem tensor_support {a b : L} {x : X.obj.V} {y : Y.obj.V}
    (hx : ∀ j, X.p.basis.repr x j ≠ 0 → X.p.degree j = a)
    (hy : ∀ l, Y.p.basis.repr y l ≠ 0 → Y.p.degree l = b) :
    ∀ u, (X.p.tensor Y.p).basis.repr (x ⊗ₜ[ℂ] y) u ≠ 0 → (X.p.tensor Y.p).degree u = a + b := by
  rintro ⟨j,l⟩ h
  change (X.p.basis.tensorProduct Y.p.basis).repr (x ⊗ₜ[ℂ] y) (j,l) ≠ 0 at h
  rw [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at h
  exact congrArg₂ (· + ·) (hx j (right_ne_zero_of_mul h)) (hy l (left_ne_zero_of_mul h))

variable (X Y Z : t.WeightModules k)
local notation "m₀" => t.rootOrder k i
local notation "c₀" => WeightModule.RootSeries.coefficient (D) i
local notation "E₀" => dp (D) Half.pos i
local notation "F₀" => dp (D) Half.neg i

/-- Expansion of a simple-root crossing with its Cartan phases. -/
theorem rootSwap_basis (a : X.Index) (b : Y.Index) :
    t.rootSwap k i X Y (X.p.basis a ⊗ₜ[ℂ] Y.p.basis b) =
      ∑ r ∈ Finset.range m₀, c₀ r • (χ (X.p.degree a + R₊ r) (Y.p.degree b + R₋ r) •
        (Y.obj.ρ (F₀ r) (Y.p.basis b) ⊗ₜ[ℂ] X.obj.ρ (E₀ r) (X.p.basis a))) := by
  change t.cartanSwap k X Y ((X.simpleRootFactor Y i).toLinearMap _) = _
  rw [← t.rootFactor_action, rootFactor, RootFactor.partialSum, map_sum, LinearMap.sum_apply,
    map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [RootFactor.term, map_smul, LinearMap.smul_apply, FiniteModuleRep.tensorAction_tmul,
    TensorProduct.map_tmul, map_smul, t.cartanSwap_homogeneous k (X := X) (Y := Y)
      (X.p.shift .pos i r a) (Y.p.shift .neg i r b)]

local notation "α₀" => TensorProduct.assoc ℂ X.obj.V Y.obj.V Z.obj.V
local notation "C₀" => t.cartanSwap k
local notation "B₀" => t.rootSwap k i
local notation "O₀" => RootFactor.outerAction X Y Z i

theorem cartanSwap_forward :
    (TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V).toLinearMap ∘ₗ
        (C₀ X (Y ⊗ Z)).toLinearMap ∘ₗ O₀ .neg m₀ ∘ₗ (α₀).toLinearMap =
      (B₀ X Z).toLinearMap.lTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc ℂ Y.obj.V X.obj.V Z.obj.V).toLinearMap ∘ₗ
        (C₀ X Y).toLinearMap.rTensor Z.obj.V := by
  apply ((X.p.basis.tensorProduct Y.p.basis).tensorProduct Z.p.basis).ext
  rintro ⟨⟨a,b⟩,c⟩
  simp only [Basis.tensorProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    cartanSwap_apply, ← TensorProduct.smul_tmul', map_smul, rootSwap_basis,
    TensorProduct.tmul_sum, Finset.smul_sum]
  change (TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V)
    (C₀ X (Y ⊗ Z) (O₀ .neg m₀ (X.p.basis a ⊗ₜ[ℂ] (Y.p.basis b ⊗ₜ[ℂ] Z.p.basis c)))) = _
  erw [RootFactor.outerAction_tmul, map_sum, map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro r _
  erw [t.signedTorus_action k (Y.p.toral b) .neg i r]
  erw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
    t.cartanSwap_homogeneous k (X := X) (Y := Y ⊗ Z) (X.p.shift .pos i r a)
      (t.tensor_support k (X := Y) (Y := Z) (WeightModule.preserves (𝟙 Y) b) (Z.p.shift .neg i r c)),
    map_smul, map_smul, TensorProduct.assoc_tmul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, smul_comm (χ _ _) (c₀ r)]
  congr 1
  rw [smul_smul, smul_smul, phase_forward]
  rfl

theorem cartanSwap_reverse :
    (TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        (C₀ (X ⊗ Y) Z).toLinearMap ∘ₗ (α₀).symm.toLinearMap ∘ₗ O₀ .pos m₀ =
      (B₀ X Z).toLinearMap.rTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc ℂ X.obj.V Z.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        (C₀ Y Z).toLinearMap.lTensor X.obj.V := by
  apply (X.p.basis.tensorProduct (Y.p.basis.tensorProduct Z.p.basis)).ext
  rintro ⟨a,b,c⟩
  simp only [Basis.tensorProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    cartanSwap_apply, TensorProduct.tmul_smul, map_smul, rootSwap_basis,
    RootFactor.outerAction_tmul, map_sum, TensorProduct.sum_tmul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  erw [t.signedTorus_action k (Y.p.toral b) .pos i r]
  erw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, map_smul, LinearEquiv.coe_coe,
    t.cartanSwap_homogeneous k (X := X ⊗ Y) (Y := Z)
      (t.tensor_support k (X := X) (Y := Y) (X.p.shift .pos i r a) (WeightModule.preserves (𝟙 Y) b))
      (Z.p.shift .neg i r c), map_smul, map_smul, TensorProduct.assoc_symm_tmul,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_comm (χ _ _) (c₀ r)]
  congr 1
  rw [smul_smul, smul_smul, phase_reverse]
  rfl

end CatLib.WZW.DynkinType
