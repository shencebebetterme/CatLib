/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:43:24 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPairingChange

/-! # Reassociating positive pairings -/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
  {M N L Q R Y Y' : PicardModule k C}

local notation "F" => toBrauerPicard k C
local notation "𝒫" => Center.ofBraided C
local notation "℘" => positiveNormalization k C
attribute [local instance] rightDual

open BrauerPicard (ofProduct)
open PositivePairing (comparison)

variable {T : PositivePairing M N L} {U : PositivePairing L Q Y}
    {V : PositivePairing N Q R} {W : PositivePairing M R Y'}

/-- The two triple products are compared by a module equivalence. -/
theorem IsModuleProduct.lift_assoc (hT : IsModuleProduct.{u,u+1} T)
    (hU : IsModuleProduct.{u,u+1} U)
    (hV : IsModuleProduct.{u,u+1} V)
    (hW : IsModuleProduct.{u,u+1} W) :
    ∃ a : Y ⟶ Y', ofProduct T ▷ Q.positiveBimodule ≫ ofProduct U ≫ (F).map a =
      (α_ M.positiveBimodule N.positiveBimodule Q.positiveBimodule).hom ≫
        M.positiveBimodule ◁ ofProduct V ≫ ofProduct W := by
  simp only [← Category.assoc]
  apply lift_triangle
  intro J e
  simp only [Category.assoc] at e
  let := Y.fusionBimodule.functor_linear Y'.fusionBimodule J.functor
  have d := (BrauerPicard.reassociation_iff (P := Y'.positiveBimodule) T (U.ofTargetEquivalence J) V W).mpr
    (by rw [BrauerPicard.ofProduct_changeTarget]; exact e)
  let γ := Y.translation.changeIso Y'.translation J
  have w := ((PositivePairing.realizes T).reassociationAlong_iff (PositivePairing.realizes U)
    (PositivePairing.realizes V) (PositivePairing.realizes W) (hasInverse.{u,u+1} Y') γ J
    (Y.translation.changeIso_preservedBy Y'.translation J)).mp d
  intro X
  let Z := (𝒫).obj X
  apply (cancel_epi ((comparison U).hom.app Z)).mp
  apply (cancel_epi (Q.centralTransport.map ((comparison T).hom.app Z))).mp
  rw [← Category.assoc _ (γ.hom.app Z), ← Category.assoc _ _ (Y'.positiveIso X).hom,
    w Z, Category.assoc, (isModuleProduct_iff W).mp hW X,
    ← (comparison V).hom.naturality_assoc (M.positiveIso X).hom, (isModuleProduct_iff V).mp hV X,
    (isModuleProduct_iff U).mp hU X, ← Functor.map_comp_assoc, (isModuleProduct_iff T).mp hT X,
    Functor.map_comp, Category.assoc]
  rfl

end CatLib.PicardModule
