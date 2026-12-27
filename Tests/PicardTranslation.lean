/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:41:04 +08:00
-/
import CatLib.FusionCategory.Morita.PicardPositiveChange

/-! Positive lifts and horizontal composition on the center of the acting category. -/

open CategoryTheory CatLib CatLib.PicardModule
universe u
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
    (M N : PicardModule k C)
    (e : ModuleEquivalence C M.carrier M.carrier)
    (d : ModuleEquivalence C N.carrier N.carrier)

local notation "A" => M.bimoduleEquivalence M e
local notation "B" => N.bimoduleEquivalence N d
local notation "P" => M.product N

example : (A).functor.toModuleFunctor = e.toModuleFunctor := rfl

example : ∃ g : ModuleEquivalence C (P).carrier (P).carrier,
    M.IsProductChange N (A) (B) ((P).bimoduleEquivalence (P) g) ∧
    (productComparison.{u,u+1} M N).hom ≫ (centralChange.{u,u+1} (P) ((P).bimoduleEquivalence (P) g)).hom =
      Functor.whiskerRight (centralChange.{u,u+1} M (A)).hom N.centralTransport ≫
      Functor.whiskerLeft M.centralTransport (centralChange.{u,u+1} N (B)).hom ≫
      (productComparison.{u,u+1} M N).hom := by
  obtain ⟨g,hg,_⟩ := exists_productLift.{u,u+1} M N e d
  exact ⟨g,hg,(isProductChange_iff.{u,u+1} M N _ _ _).mp hg⟩
