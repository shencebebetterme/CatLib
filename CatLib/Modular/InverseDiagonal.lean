/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:14:47 +08:00
-/
module

public import CatLib.Modular.CongruenceCoordinates

/-! # Fourier projection with the inverse-diagonal Galois convention -/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups
variable {N : ℕ} [NeZero N] {L : Type*} [Fintype L]
variable {θ : L → ℂ} {S : L → L → ℂ} (M : CongruenceMatrices (N:=N) θ S)

/-- In the column representation, the power automorphism `ζ ↦ ζ^u`
acts on a rotated basis vector through `H(u⁻¹)`. Inverting the Dirichlet
character converts to (3.8) while preserving its conductor. -/
theorem conductor_bound_coordinates_inverse_diagonal {I O : Type*} [Fintype I] [Fintype O]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (X : I ↪ L) (Y : O ↪ L) (a : I → ℂ)
    (unit : ∀ i, ‖a i‖=1) (fixedX : ∀ i, θ (X i)^k=1) (fixedY : ∀ j, θ (Y j)^k=1)
    (diagonals : ∀ u : (ZMod N)ˣ, ∃ π : Equiv.Perm I,
      (∀ i, M.action (diagonal u⁻¹) (basisVector (X i)) = basisVector (X (π i))) ∧
      ∀ i, a i = χ u * a (π i)) :
    ∑ j, ‖∑ i, a i * S (X i) (Y j)‖^2 ≤
      (Fintype.card I:ℝ) * ((χ.conductor.gcd (k^2):ℝ) / χ.conductor) := by
  rw [← DirichletCharacter.conductor_inv χ]
  apply conductor_bound_coordinates M χ⁻¹ k X Y a unit fixedX fixedY
  intro u
  obtain ⟨π,action,transform⟩ := diagonals u⁻¹
  refine ⟨π,by simpa only [inv_inv] using action,fun i => ?_⟩
  rw [transform i]
  congr 1
  rw [←MulChar.coe_toUnitHom,map_inv,Units.val_inv_eq_inv_val,MulChar.coe_toUnitHom,MulChar.inv_apply_eq_inv,Ring.inverse_eq_inv]

end CatLib.CongruenceProjection
