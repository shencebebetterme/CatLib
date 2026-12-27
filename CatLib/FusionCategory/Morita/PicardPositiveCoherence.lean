/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:48:48 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPositivePairing

/-! # Coherence tests for Picard multiplication arrows

The faithful strong monoidal inclusion reflects the comparison squares for
pairs and triples. The unit constraints use the same regular equivalence in
both comparisons.
-/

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
  {M N L M' N' L' : PicardModule k C}

local notation "F" => toBrauerPicard k C
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
open BrauerPicard (ofProduct)
open Functor.LaxMonoidal

namespace IsModuleProduct

/-- A square in the Picard groupoid is precisely a balanced bimodule square. -/
theorem isProductMap_iff {T : PositivePairing M N L} {U : PositivePairing M' N' L'}
    (hT : IsModuleProduct.{u,u+1} T) (hU : IsModuleProduct.{u,u+1} U)
    (e : ModuleEquivalence C M.carrier M'.carrier)
    (d : ModuleEquivalence C N.carrier N'.carrier)
    (a : ModuleEquivalence C L.carrier L'.carrier) :
    T.IsProductMap U (M.bimoduleEquivalence M' e) (N.bimoduleEquivalence N' d)
      (L.bimoduleEquivalence L' a) ↔
      hT.toHom ≫ ofEquivalence a = (ofEquivalence e ⊗ₘ ofEquivalence d) ≫ hU.toHom := by
  rw [BrauerPicard.isProductMap_iff, ← (F).map_injective.eq_iff, ← cancel_epi (μ (F) M N),
    Functor.map_comp, Functor.map_comp, map_toHom_assoc, ← μ_natural_assoc, map_toHom]
  rfl

/-- The associator square detects an actual isomorphism between the two
balanced triple products, compatible with all outer and middle actions. -/
theorem reassociation_iff {Q R Y : PicardModule k C}
    {T : PositivePairing M N L} {U : PositivePairing L Q Y}
    {V : PositivePairing N Q R} {W : PositivePairing M R Y}
    (hT : IsModuleProduct.{u,u+1} T) (hU : IsModuleProduct.{u,u+1} U)
    (hV : IsModuleProduct.{u,u+1} V) (hW : IsModuleProduct.{u,u+1} W) :
    (∃ e : T.tensor.obj.tripleLeft U.tensor.obj ≅ V.tensor.obj.tripleRight W.tensor.obj,
      BalancedBifunctor.IsReassociation T.outer U.outer V.outer W.outer e) ↔
      hT.toHom ▷ Q ≫ hU.toHom = (α_ M N Q).hom ≫ M ◁ hV.toHom ≫ hW.toHom := by
  refine (BrauerPicard.reassociation_iff T U V W).trans ?_
  rw [← (F).map_injective.eq_iff, ← cancel_epi (μ (F) (M ⊗ N) Q),
    ← cancel_epi (μ (F) M N ▷ (F).obj Q), Functor.map_comp, Functor.map_comp,
    Functor.map_comp, associativity_assoc, ← μ_natural_left_assoc, ← μ_natural_right_assoc,
    ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, map_toHom, map_toHom, map_toHom,
    map_toHom]
  rfl

local notation "I" => regularRepresentative k C

/-- Compatibility with left multiplication by the regular module. -/
theorem leftUnit_iff {T : PositivePairing I M L} (hT : IsModuleProduct.{u,u+1} T)
    (a : ModuleEquivalence C L.carrier M.carrier) :
    T.IsProductMap (BrauerPicard.leftAction M.positiveBimodule) (positiveUnitEquivalence k C)
      (.refl C C M.fusionBimodule.carrier) (L.bimoduleEquivalence M a) ↔
        hT.toHom ≫ ofEquivalence a = (λ_ M).hom := by
  rw [BrauerPicard.isProductMap_iff, BrauerPicard.ofProduct_leftAction,
    ← (F).map_injective.eq_iff, ← cancel_epi (μ (F) I M),
    Functor.map_comp, map_toHom_assoc, toBrauerPicard_map]
  erw [BrauerPicard.ofEquivalence_refl, tensorHom_id]
  have e : μ (F) I M ≫ (F).map (λ_ M).hom =
      (positiveUnitIso k C).hom ▷ (F).obj M ≫ (λ_ ((F).obj M)).hom := by
    apply (cancel_epi (ε (F) ▷ (F).obj M)).mp
    erw [← left_unitality (F) M, toBrauerPicard_ε, inv_hom_whiskerRight_assoc]
  rw [e]
  rfl

/-- Compatibility with right multiplication by the regular module. -/
theorem rightUnit_iff {T : PositivePairing M I L} (hT : IsModuleProduct.{u,u+1} T)
    (a : ModuleEquivalence C L.carrier M.carrier) :
    T.IsProductMap (BrauerPicard.rightAction M.positiveBimodule)
      (.refl C C M.fusionBimodule.carrier) (positiveUnitEquivalence k C)
      (L.bimoduleEquivalence M a) ↔ hT.toHom ≫ ofEquivalence a = (ρ_ M).hom := by
  rw [BrauerPicard.isProductMap_iff, BrauerPicard.ofProduct_rightAction,
    ← (F).map_injective.eq_iff, ← cancel_epi (μ (F) M I),
    Functor.map_comp, map_toHom_assoc, toBrauerPicard_map]
  erw [BrauerPicard.ofEquivalence_refl, id_tensorHom]
  have e : μ (F) M I ≫ (F).map (ρ_ M).hom =
      (F).obj M ◁ (positiveUnitIso k C).hom ≫ (ρ_ ((F).obj M)).hom := by
    apply (cancel_epi ((F).obj M ◁ ε (F))).mp
    erw [← right_unitality (F) M, toBrauerPicard_ε, whiskerLeft_inv_hom_assoc]
  rw [e]
  rfl

end IsModuleProduct
end CatLib.PicardModule
