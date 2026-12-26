/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:36:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.LinearMaps
public import CatLib.HopfAlgebra.Smash.Covariance
public import CatLib.TensorCategory.Exterior.Swap
public import CatLib.TensorCategory.Module.FusionInternalHom

/-! # The internal Hom of Hopf module algebra representations (FGS Remark 3.11)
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
open FiniteModuleRep MonObj
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H

open LeftActionModules LeftActionModules.Braided
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

open QuantumDouble
attribute [local instance] LeftActionModules.rightAction
variable {B : FiniteModuleRep k H} [MonObj B]
  (M N : LeftActionModules (FiniteModuleRep k H) B)
local notation "L" => regular k H
variable [BraidedCategory (FiniteModuleRep k H)]
variable {Z : FiniteModuleRep k H} (h : ModuleInternalHom (FiniteModuleRep k H) M N Z)
local notation "g" => regularHomEquiv k H Z
local notation "e" => ModuleInternalHom.actingHomLinearEquiv k h (L)

abbrev rightEvaluation : M.A ⊗ Z ⟶ N.A := (β_ M.A Z).hom ≫ h.eval.f
local notation "ev" => rightEvaluation M N h

/-- The internal Hom of left modules has precisely the ordinary
`B`-linear maps as its underlying vector space. -/
def homEquiv : Z.V ≃ₗ[k] intertwiners M N :=
  (g).symm.trans ((e).trans ((Linear.homCongr k (swap M (L)).symm
    (Iso.refl N)).trans (freeIntertwiners M N)))

theorem homEquiv_apply (z : Z.V) (x : M.A.V) :
    (homEquiv M N h z).val x = (ev).hom.hom (x ⊗ₜ[k] z) := by
  let u := (g).symm z
  change (freeIntertwiners M N (((swap M (L)).hom ≫ u ⊵ₗ M ≫ h.eval) ≫ 𝟙 N)).val x = _
  rw [comp_id, ← assoc, swap_natural, assoc, freeIntertwiners_apply]
  change (ev).hom.hom (x ⊗ₜ[k] u.hom.hom (1 : H)) = _
  rw [show u.hom.hom (1 : H) = z from (g).apply_symm_apply z]

/-- The last formula of FGS Remark 3.11, including the reversal of
coproduct legs and the inverse antipode. -/
theorem hom_action (z : Z.V) (x : M.A.V) (a : H) {ι : Type*} (r : Coalgebra.Repr k a ι) :
    (homEquiv M N h (Z.ρ a z)).val x =
      ∑ i ∈ r.index, N.A.ρ (r.right i)
        ((homEquiv M N h z).val (M.A.ρ ((finite_antipode_bijective k H).inverse (r.left i)) x)) := by
  simp only [homEquiv_apply]
  exact covariance M.A N.A Z (ev) a r x z

end CatLib.SmashProductPresentation
