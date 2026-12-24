/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:11:47 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.MapResolution
public import CatLib.CategoryTheory.Homological.Bar.Cocycle
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Adjunction on cochains and on cohomology

A family of linear isomorphisms natural in the terms of the
resolution induces an isomorphism in cohomology. The categories
can have different morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Augmented

variable {C E : Type*} [Category* C] [Category* E]
  [Preadditive C] [Preadditive E] (P : Augmented C)
  (k : Type*) [CommRing k] [Linear k C] [Linear k E]

variable (L : C ⥤ E) [L.PreservesZeroMorphisms] {X : C} {Y : E}
  (e : ∀ Z : C, (L.obj Z ⟶ Y) ≃ₗ[k] (Z ⟶ X))
  (nat : ∀ ⦃Z Z' : C⦄ (f : Z ⟶ Z') (t : L.obj Z' ⟶ Y),
    e Z (L.map f ≫ t) = f ≫ e Z' t) (n : ℕ)

include nat in
theorem transfer_closed (f : L.obj (P.obj (n+1)) ⟶ Y) :
    f ∈ (P.map L).cocycles k Y n ↔ e _ f ∈ P.cocycles k X n := by
  change L.map (P.d (n+1)) ≫ f = 0 ↔ P.d (n+1) ≫ e _ f = 0
  rw [← nat, EmbeddingLike.map_eq_zero_iff]

def transferCycles : (P.map L).cocycles k Y n ≃ₗ[k] P.cocycles k X n :=
  (e _).ofSubmodules _ _ (by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (P.transfer_closed k L e nat n a).mp ha
    · intro hx
      obtain ⟨a, rfl⟩ := (e _).surjective x
      exact ⟨a, (P.transfer_closed k L e nat n a).mpr hx, rfl⟩)

theorem transfer_zero (f : (P.map L).cocycles k Y n) :
    P.classOf k X n (P.transferCycles k L e nat n f) = 0 ↔
      (P.map L).classOf k Y n f = 0 := by
  rw [classOf_eq_zero, classOf_eq_zero]
  cases n with
  | zero =>
    rw [boundary_zero, boundary_zero]
    change e _ f.val = 0 ↔ f.val = 0
    exact EmbeddingLike.map_eq_zero_iff
  | succ n =>
    rw [boundary_succ, boundary_succ]
    change (∃ b, P.d (n+1) ≫ b = e _ f.val) ↔ ∃ b, L.map (P.d (n+1)) ≫ b = f.val
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨b, rfl⟩ := (e _).surjective b
      exact ⟨b, (e _).injective (by rw [nat, hb])⟩
    · rintro ⟨b, hb⟩
      exact ⟨e _ b, by rw [← nat, hb]⟩

def transferClass : ((P.map L).complex k Y).homology n →ₗ[k] (P.complex k X).homology n :=
  LinearMap.liftOfSurjective ((P.map L).classOf_surjective k Y n)
    ⟨(P.classOf k X n).comp (P.transferCycles k L e nat n).toLinearMap,
      fun f => (P.transfer_zero k L e nat n f).mpr⟩

theorem transferClass_apply (f : (P.map L).cocycles k Y n) :
    P.transferClass k L e nat n ((P.map L).classOf k Y n f) =
      P.classOf k X n (P.transferCycles k L e nat n f) :=
  LinearMap.equivOfSurjective_apply _ _

def transfer : ((P.map L).complex k Y).homology n ≃ₗ[k] (P.complex k X).homology n :=
  LinearEquiv.ofBijective (P.transferClass k L e nat n) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨f, rfl⟩ := (P.map L).classOf_surjective k Y n x
      rwa [transferClass_apply, transfer_zero] at hx
    · intro y
      obtain ⟨g, rfl⟩ := P.classOf_surjective k X n y
      obtain ⟨f, rfl⟩ := (P.transferCycles k L e nat n).surjective g
      exact ⟨_, P.transferClass_apply k L e nat n f⟩)

end Augmented

end CatLib
