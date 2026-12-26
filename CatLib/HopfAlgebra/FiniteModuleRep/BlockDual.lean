/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:19:10 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.BlockProjector

/-! # The dual principal block under a regular self-duality
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra QuasitriangularStructure
open scoped RingTheory.LinearMap ModuleCat
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "I" => FiniteModuleRep.unit k (B)
local notation "A" => regularBimodule k H
local notation "E" => augmentation k H
local notation "𝜀" => counit (R := k)
open Module


variable {X : FiniteModuleRep k (H ⊗[k] H)} (r : Retract X (regularBimodule k H))
local notation "P" => r.r ≫ r.i
local notation "ε₀" => Bialgebra.counitAlgHom k H
variable (e : FiniteModuleRep.dual (regularBimodule k H) ≅ regularBimodule k H)
local notation "ε₁" => counit (R := k) («A» := H)

/-- Transpose the projection, using a self-duality to view its image
as a summand of the regular bimodule. -/
def dualRetract : Retract (FiniteModuleRep.dual X) (A) where
  i := rightAdjointMate r.r ≫ e.hom
  r := e.inv ≫ rightAdjointMate r.i
  retract := by
    rw [assoc, Iso.hom_inv_id_assoc, ← comp_rightAdjointMate, r.retract,
      rightAdjointMate_id]
    rfl

local notation "s₀" => dualRetract k H r e

theorem dual_projector : (s₀).r ≫ (s₀).i = e.inv ≫ rightAdjointMate (P) ≫ e.hom := by
  simp only [dualRetract, comp_rightAdjointMate, assoc]

/-- A regular self-duality carrying the counit to a left integral
fixes the principal block projector. -/
theorem dual_principal (c : IsRelativeCover (U) (r.i ≫ E))
    (ht : e.hom.hom.hom (ε₁) ∈ leftIntegrals (ε₀))
    (nz : e.hom.hom.hom (ε₁) ≠ (0 : H)) :
    IsRelativeCover (U) ((s₀).i ≫ E) := by
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := B)
  refine (block_cover_iff k H (s₀)).mpr
    ⟨indecomposable_rightDual ((block_cover_iff k H r).mp c).1, ?_⟩
  have fix : endMap k H ((s₀).r ≫ (s₀).i) (e.hom.hom.hom (ε₁)) = e.hom.hom.hom (ε₁) := by
    rw [dual_projector]
    change (e.hom ≫ e.inv ≫ rightAdjointMate (P) ≫ e.hom).hom.hom (ε₁) = _
    rw [Iso.hom_inv_id_assoc]
    exact congrArg e.hom.hom (principal_transpose k H r c)
  intro zero
  apply augmentation_ne_zero_of_integral k H ht nz _ fix
  rw [assoc, zero, comp_zero]

theorem dual_principal_projector (c : IsRelativeCover (U) (r.i ≫ E))
    (ht : e.hom.hom.hom (ε₁) ∈ leftIntegrals (ε₀))
    (nz : e.hom.hom.hom (ε₁) ≠ (0 : H)) :
    (P) = (s₀).r ≫ (s₀).i :=
  principal_unique k H r (s₀) c (dual_principal k H r e c ht nz)

end Diagonal

end CatLib.FiniteModuleRep
