/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:35:16 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.RegularTensor

/-! # Covariance of bilinear maps and the inverse-antipode action on Hom
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open FiniteModuleRep
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H


open Module
variable (X Y Z : FiniteModuleRep k H)
local notation "s" => finite_antipode_bijective k H
local notation "D" => inverseDual (s) X
local notation "e" => dualTensorHomEquiv k X.V Y.V
local notation "S" => HasBijectiveAntipode.inverse (s)

/-- The action on the linear Hom underlying the right internal Hom. -/
theorem conjugate (h : H) {ι : Type*} (r : Coalgebra.Repr k h ι) (v : Dual k X.V ⊗[k] Y.V)
    (x : X.V) :
    (e) ((tensor (D) Y).ρ h v) x =
      ∑ i ∈ r.index, Y.ρ (r.right i) ((e) v (X.ρ ((S) (r.left i)) x)) := by
  induction v with
  | tmul φ y =>
    rw [tensor_ρ_apply_tmul, ← r.eq, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.map_tmul, dualTensorHomEquiv_tmul, dualTensorHomEquiv_tmul, map_smul]
    rfl
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, Finset.sum_add_distrib]

theorem uncurry_apply (g : Z ⟶ (D) ⊗ Y) (x : X.V) (z : Z.V) :
    letI := inverseExactPairing (s) X
    ((tensorLeftHomLinearEquiv k Z (D) X Y).symm g).hom.hom (x ⊗ₜ[k] z) =
      (e) (g.hom.hom z) x := by
  let := inverseExactPairing (s) X
  have eq (v : Dual k X.V ⊗[k] Y.V) :
      ((α_ X (D) Y).inv ≫ ε_ (D) X ▷ Y ≫ (λ_ Y).hom).hom.hom (x ⊗ₜ[k] v) = (e) v x := by
    induction v with
    | tmul _ _ => rfl
    | add a b ha hb =>
      rw [TensorProduct.tmul_add, map_add, map_add, LinearMap.add_apply, ha, hb]
  exact eq (g.hom.hom z)

/-- Inverse-antipode formula in FGS Remark 3.11 for any equivariant
bilinear map. It needs no quasitriangular structure. -/
theorem covariance (g : X ⊗ Z ⟶ Y) (h : H) {ι : Type*} (r : Coalgebra.Repr k h ι)
    (x : X.V) (z : Z.V) :
    g.hom.hom (x ⊗ₜ[k] Z.ρ h z) =
      ∑ i ∈ r.index, Y.ρ (r.right i) (g.hom.hom (X.ρ ((S) (r.left i)) x ⊗ₜ[k] z)) := by
  let := inverseExactPairing (s) X
  obtain ⟨f, rfl⟩ := (tensorLeftHomLinearEquiv k Z (D) X Y).symm.surjective g
  simp only [uncurry_apply, f.comm]
  exact conjugate X Y h r _ _

end CatLib.SmashProductPresentation
