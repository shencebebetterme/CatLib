/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:47:55 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPositiveTensor

/-! # Arrows represented by positive pairings

Every arrow out of a Picard tensor is realized by a compatible universal
pairing. Equality of arrows is balanced bimodule isomorphism.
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

variable {T U : PositivePairing M N L}

/-- The inclusion sends the lifted arrow to the class of the pairing. -/
theorem exists_toHom (hT : IsModuleProduct.{u,u+1} T) :
    ∃ a : M ⊗ N ⟶ L, μ (F) M N ≫ (F).map a = ofProduct T := by
  obtain ⟨a,ha⟩ := (positiveProduct_isModuleProduct.{u,u+1} M N).lift_change hT (𝟙 M) (𝟙 N)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id,
    Category.id_comp] at ha
  exact ⟨a,ha⟩

/-- The multiplication arrow of a compatible pairing. -/
def toHom (hT : IsModuleProduct.{u,u+1} T) : M ⊗ N ⟶ L :=
  hT.exists_toHom.choose

@[reassoc] theorem map_toHom (hT : IsModuleProduct.{u,u+1} T) :
    μ (F) M N ≫ (F).map hT.toHom = ofProduct T := hT.exists_toHom.choose_spec

theorem toHom_eq_iff (hT : IsModuleProduct.{u,u+1} T) (hU : IsModuleProduct.{u,u+1} U) :
    hT.toHom = hU.toHom ↔ T.IsEquivalent U := by
  rw [← (F).map_injective.eq_iff, ← cancel_epi (μ (F) M N), map_toHom, map_toHom,
    BrauerPicard.ofProduct_eq_iff]

@[simp] theorem toHom_positiveProduct (M N : PicardModule k C) :
    (positiveProduct_isModuleProduct.{u,u+1} M N).toHom = 𝟙 (M ⊗ N) := by
  apply (F).map_injective
  apply (cancel_epi (μ (F) M N)).mp
  rw [map_toHom, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

omit [CharZero k] in
/-- A module equivalence preserves the right lineator equation by postcomposition. -/
theorem changeTarget (hT : IsModuleProduct.{u,u+1} T)
    (e : ModuleEquivalence C L.carrier L'.carrier) :
    letI := L.fusionBimodule.functor_linear L'.fusionBimodule (L.bimoduleEquivalence L' e).functor
    IsModuleProduct.{u,u+1} (M := M) (N := N) (L := L')
      (T.ofTargetEquivalence (L.bimoduleEquivalence L' e)) := by
  let := L.fusionBimodule.functor_linear L'.fusionBimodule (L.bimoduleEquivalence L' e).functor
  intro m X n
  let J := e.toModuleFunctor.toFunctor
  let a := Functor.LaxLeftLinear.μₗ J X (T.tensor.obj.toFunctor.obj (m,n))
  change a ≫ J.map (T.outer.rightIso m n X).hom =
    (a ≫ J.map (T.outer.leftIso X m n).hom) ≫ J.map (T.tensor.obj.balance m X n).hom
  erw [hT m X n, Functor.map_comp, Category.assoc]

theorem toHom_changeTarget (hT : IsModuleProduct.{u,u+1} T)
    (e : ModuleEquivalence C L.carrier L'.carrier) :
    (hT.changeTarget e).toHom = hT.toHom ≫ ofEquivalence e := by
  apply (F).map_injective
  apply (cancel_epi (μ (F) M N)).mp
  rw [map_toHom, Functor.map_comp, map_toHom_assoc, toBrauerPicard_map]
  exact BrauerPicard.ofProduct_changeTarget (P' := L'.positiveBimodule) T (L.bimoduleEquivalence L' e)

theorem toHom_surjective (a : M ⊗ N ⟶ L) :
    ∃ T : PositivePairing M N L, ∃ hT : IsModuleProduct.{u,u+1} T, hT.toHom = a := by
  obtain ⟨e,rfl⟩ := ofEquivalence_surjective a
  exact ⟨_,(positiveProduct_isModuleProduct.{u,u+1} M N).changeTarget e,
    ((positiveProduct_isModuleProduct.{u,u+1} M N).toHom_changeTarget e).trans
      (by rw [toHom_positiveProduct, Category.id_comp])⟩

end IsModuleProduct
end CatLib.PicardModule
