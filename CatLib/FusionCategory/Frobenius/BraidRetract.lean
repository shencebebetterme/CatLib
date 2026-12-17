/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:44:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidSplitting

/-! # Retracts in either variable of the braid multiplicity representation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary Representation
namespace Slots
variable (X S : C)

open BraidPadding (powerMap powerMap_retract move_powerMap)
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

theorem by_embedding {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : V →ₗ[ℂ] W) (inj : Function.Injective f) (nat : ∀ g x, f (ρ g x) = σ g (f x))
    (ss : σ.IsSemisimpleRepresentation) : ρ.IsSemisimpleRepresentation := by
  let u := IntertwiningMap.equivLinearMapAsModule ρ σ
    (f.intertwiningMap_of_isIntertwiningMap _ _ nat)
  have hu : Function.Injective u :=
    σ.asModuleEquiv.symm.injective.comp (inj.comp ρ.asModuleEquiv.injective)
  have h := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp ss
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
    (IsSemisimpleModule.of_injective u hu)

theorem by_retract {A B : C} (e : Retract X A) (d : Retract S B)
    (ss : (multiplicities A B n).IsSemisimpleRepresentation) :
    (multiplicities X S n).IsSemisimpleRepresentation := by
  let f : (S ⟶ BraidPadding.word X n) →ₗ[ℂ] (B ⟶ BraidPadding.word A n) :=
    (Linear.rightComp ℂ B (powerMap e.i n)).comp (Linear.leftComp ℂ _ d.r)
  refine by_embedding _ _ f ?_ ?_ ss
  · let q (v : B ⟶ BraidPadding.word A n) := d.i ≫ v ≫ powerMap e.r n
    apply Function.LeftInverse.injective (g := q)
    intro x
    change d.i ≫ ((d.r ≫ x) ≫ powerMap e.i n) ≫ powerMap e.r n = x
    rw [Category.assoc, powerMap_retract,Category.comp_id,← Category.assoc,d.retract,
      Category.id_comp]
  · intro g x
    change (d.r ≫ x ≫ BraidPadding.move X g) ≫ powerMap e.i n =
      ((d.r ≫ x) ≫ powerMap e.i n) ≫ BraidPadding.move A g
    simp only [Category.assoc,move_powerMap]

end Slots
end CatLib.Frobenius.Disk
