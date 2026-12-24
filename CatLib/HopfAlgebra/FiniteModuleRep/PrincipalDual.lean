/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:19:40 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.BlockDual

/-! # Self-duality of the principal block (FGS Proposition 5.7)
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
variable (q : QuasitriangularStructure k H)
variable (c : IsRelativeCover (restrict k (Bialgebra.comulAlgHom k H)) (r.i ≫ augmentation k H))
variable {t : H} (hl : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
  (nz : t ≠ 0) (hr : t ∈ rightIntegrals (Bialgebra.counitAlgHom k H))
local notation "e₀" => regularDualIso k H q hl nz hr
local notation "s₀" => dualRetract k H r (e₀)

include c in
theorem principal_dual_projector : (P) = (s₀).r ≫ (s₀).i := by
  refine dual_principal_projector k H r (e₀) c ?_ ?_
  · rw [regularDualIso_counit]
    exact hl
  · rw [regularDualIso_counit]
    exact nz

/-- Restrict the corrected integral map to the dual principal summand. -/
def principalDualIso : FiniteModuleRep.dual X ≅ X where
  hom := (s₀).i ≫ r.r
  inv := r.i ≫ (s₀).r
  hom_inv_id := by
    rw [assoc, ← assoc r.r, principal_dual_projector k H r q c hl nz hr,
      assoc, Retract.retract, comp_id, Retract.retract]
  inv_hom_id := by
    rw [assoc, ← assoc (s₀).r, ← principal_dual_projector k H r q c hl nz hr,
      assoc, Retract.retract, comp_id, Retract.retract]

theorem principalDualIso_hom :
    (principalDualIso k H r q c hl nz hr).hom ≫ r.i = rightAdjointMate r.r ≫ (e₀).hom := by
  change ((s₀).i ≫ r.r) ≫ r.i = (s₀).i
  rw [assoc, principal_dual_projector k H r q c hl nz hr, Retract.retract_assoc]

include c q in
theorem principal_self_dual_of_unimodular (hu : HasCoincidentIntegrals (ε₀)) :
    Nonempty (FiniteModuleRep.dual X ≅ X) := by
  obtain ⟨a, h, n⟩ := IntegralPairing.exists_leftIntegral k H
  have ha : a ∈ rightIntegrals (ε₀) := (show leftIntegrals (ε₀) = rightIntegrals (ε₀) from hu) ▸ h
  exact ⟨principalDualIso k H r q c h n ha⟩

include c in
theorem principal_self_dual (hq : q.IsFactorizable) : Nonempty (FiniteModuleRep.dual X ≅ X) :=
  principal_self_dual_of_unimodular k H r q c (unimodular_of_factorizable k H q hq)

end Diagonal

end CatLib.FiniteModuleRep
