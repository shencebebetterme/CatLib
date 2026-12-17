/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:54:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskChange
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The two faces adjacent to an empty slot coincide -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "T" => total (⨁ F)
local notation "P" => IndTensor.pair


open MonObj
variable (a b d e s : Index I)
local notation "A" => part F a
local notation "B" => part F b
local notation "D" => part F d
local notation "E" => part F e
local notation "S" => part F s


variable (v : 𝟙_ C ⟶ objectFive F a b d e s)


theorem cancel0 (h : b.1 = 0) :
    putFour F (merge a b) d e s (v ≫ edge0 F a b d e s) =
    putFour F a (merge b d) e s (v ≫ edge1 F a b d e s) := by
  obtain ⟨u,hu⟩ := empty_slot F _ h
  rw [change0 F a b d e s v (drop_right F a b hu),
    change1 F a b d e s v (drop_left F b d hu)]
  congr 1
  monoidal

theorem cancel1 (h : d.1 = 0) :
    putFour F a (merge b d) e s (v ≫ edge1 F a b d e s) =
    putFour F a b (merge d e) s (v ≫ edge2 F a b d e s) := by
  obtain ⟨u,hu⟩ := empty_slot F _ h
  rw [change1 F a b d e s v (drop_right F b d hu),
    change2 F a b d e s v (drop_left F d e hu)]
  congr 1
  monoidal

theorem cancel2 (h : e.1 = 0) :
    putFour F a b (merge d e) s (v ≫ edge2 F a b d e s) =
    putFour F a b d (merge e s) (v ≫ edge3 F a b d e s) := by
  obtain ⟨u,hu⟩ := empty_slot F _ h
  rw [change2 F a b d e s v (drop_right F d e hu),
    change3 F a b d e s v (drop_left F e s hu)]
  congr 1
  monoidal

theorem cancel3 (p : PivotalStructure C) (h : s.1 = 0) :
    putFour F a b d (merge e s) (v ≫ edge3 F a b d e s) =
    putFour F (merge s a) b d e (edge4 F p a b d e s v) := by
  obtain ⟨u,hu⟩ := empty_slot F _ h
  rw [change3 F a b d e s v (drop_right F e s hu),
    change4 F a b d e s v p (drop_left F s a hu)]
  congr 1
  let X := objectFour F a b d e
  have h₁ := rotateForm_natural_rest p u v
  have h₂ : rotateForm p X (𝟙_ C) (v ≫ X ◁ u) =
      (v ≫ X ◁ u ≫ (ρ_ X).hom) ≫ (λ_ X).inv := by
    have h₃ := rotateForm_to_unit p (Iso.ext (pivotal_unit_component p))
      (v ≫ X ◁ u ≫ (ρ_ X).hom)
    rwa [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id] at h₃
  rw [h₁] at h₂
  trans (rotateForm p X S v ≫ u ▷ X) ≫ (λ_ X).hom
  · rw [h₂,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    monoidal
  · monoidal

end CatLib.Frobenius.Disk
