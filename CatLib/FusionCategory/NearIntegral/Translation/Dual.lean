/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:22:30 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Translation.Sector
public import CatLib.FusionCategory.Morita.FullTranslation

/-! # Self-duality at the exceptional sector -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

universe u v
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} {S : ClosedSimpleClasses ℂ C} (mem : ∀ i, S.mem i ↔ i ≠ ρ)
set_option quotPrecheck false
local notation "I" => SimpleClass C
local notation "P" => simpleSupport ({ρ} : Set (SimpleClass C))
local notation "M" => (simpleSupport ({ρ} : Set (SimpleClass C))).FullSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory

open MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction
local notation "B" => sector mem
local notation "T" => (sector mem).bimodule.flip.rightTranslations

def point (ρ : SimpleClass C) : (simpleSupport ({ρ} : Set (SimpleClass C))).FullSubcategory :=
  ⟨ρ.rep,(simpleSupport.rep_iff _ _).mpr rfl⟩

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

theorem compatible_app {X Y : S.Categoryᴹᵒᵖ}
    (t : (T).obj X ⟶ (T).obj Y) :
    Compatible ρ (X:=X.unmop.obj) (Y:=Y.unmop.obj) (t.hom.app (point ρ)).hom := by
  intro i hi a
  let j : S.Categoryᴹᵒᵖ := mop ⟨i.rep,(S.simple_rep _).mpr ((mem _).mpr hi)⟩
  let b : j ⊙ₗ (show (B).carrier from point ρ) ⟶ point ρ := (P).homMk a
  let z := (t.hom.app (j ⊙ₗ (show (B).carrier from point ρ))).hom
  let f := (t.hom.app (point ρ)).hom
  have nat : X.unmop.obj ◁ a ≫ f = z ≫ Y.unmop.obj ◁ a :=
    congrArg (fun g => g.hom) (t.hom.naturality b)
  have e : z ≫ (α_ Y.unmop.obj ρ.rep i.rep).inv =
      (α_ X.unmop.obj ρ.rep i.rep).inv ≫ f ▷ i.rep := by
    let F := ((T).obj X).toFunctor
    let H := ((T).obj Y).toFunctor
    let m : (B).carrier := point ρ
    have q : t.hom.app (j ⊙ₗ m) ≫ δₗ H j m = δₗ F j m ≫ j ⊴ₗ t.hom.app m := by
        apply (cancel_epi (μₗ F j m)).mp
        rw [μₗ_comp_δₗ_assoc,← Category.assoc,t.comm,Category.assoc,μₗ_comp_δₗ,Category.comp_id]
    exact congrArg (fun g => g.hom) q
  rw [nat,← Category.assoc (α_ _ _ _).inv,← e,Category.assoc,Iso.inv_hom_id_assoc]

theorem point_ext {X Y : S.Categoryᴹᵒᵖ}
    (t w : (T).obj X ⟶ (T).obj Y)
    (eq : t.hom.app (point ρ) = w.hom.app (point ρ)) : t = w := by
  apply ModuleFunctor.Hom.ext
  ext m
  let F := ((T).obj X).toFunctor
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ ((B).leftBy X.unmop).1
  apply Semisimple.map_ext_simple F ((B).semisimple m)
  intro i a
  have iso : Nonempty (i.rep ≅ (show (B).carrier from point ρ)) := by
    let := fun j : SimpleClass C => FusionCategory.projective ℂ j.rep
    have zi := simpleSupport.simple_underlying ({ρ} : Set (SimpleClass C)) i.rep
    let : Simple i.rep.obj := zi
    have l : SimpleClass.of i.rep.obj = ρ :=
      i.rep.property _ ⟨(SimpleClass.repOfIso i.rep.obj).hom,(isIso_iff_nonzero _).mp (by infer_instance)⟩
    have e : SimpleClass.of i.rep.obj = SimpleClass.of ρ.rep := l.trans (SimpleClass.of_rep ρ).symm
    exact ⟨(P).isoMk (SimpleClass.of_eq_iff.mp e).some⟩
  obtain ⟨u⟩ := iso
  have q : t.hom.app i.rep = w.hom.app i.rep := by
    apply (cancel_mono (((T).obj Y).toFunctor.mapIso u).hom).mp
    rw [Functor.mapIso_hom,← t.hom.naturality,← w.hom.naturality,eq]
  rw [t.hom.naturality,w.hom.naturality,q]

def sector_fullyFaithful (mem : ∀ i, S.mem i ↔ i ≠ ρ)
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) :
    (sector mem).bimodule.flip.rightTranslations.FullyFaithful := by
  let F := (sector mem).bimodule.flip.rightTranslations
  let : F.Faithful := by
    constructor
    intro X Y f g e
    let := faithful_translation ρ
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply (tensorRight ρ.rep).map_injective
    exact congrArg (fun t : F.obj X ⟶ F.obj Y => (t.hom.app (point ρ)).hom) e
  let : F.Full := by
    constructor
    intro X Y t
    obtain ⟨g,hg⟩ := translation_full mem irr X.unmop.property Y.unmop.property _
      (compatible_app mem t)
    refine ⟨(S.property.homMk g).mop,?_⟩
    apply point_ext mem
    exact (P).hom_ext hg.symm
  exact Functor.FullyFaithful.ofFullyFaithful F

attribute [local instance] FiniteSemisimpleBimoduleCategory.linearRight
  FiniteSemisimpleBimoduleCategory.linearDouble

theorem sector_equivalence (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) :
    ((B).bimodule.flip.dualTranslations ℂ).IsEquivalence := by
  let (j : I) : Projective j.rep := FusionCategory.projective ℂ _
  let e : SimpleClass (B).carrier ≃ ({ρ} : Set I) := simpleSupport.simpleEquiv _
  let : Subsingleton (SimpleClass (B).carrier) :=
    ⟨fun i j => e.injective (Subsingleton.elim _ _)⟩
  let : Nonempty (SimpleClass (B).carrier) := ⟨e.symm ⟨ρ,rfl⟩⟩
  exact (B).dual_of_single (sector_fullyFaithful mem irr)

end CatLib.IsNearIntegralAt
