/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:54:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskChange
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Moving the cut across the first empty slot -/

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


variable (p : PivotalStructure C)

/-- Change starting slot by pivotal rotation. -/
def shift (v : 𝟙_ C ⟶ objectFour F a b d e) : 𝟙_ C ⟶ objectFour F e a b d :=
  rotateForm p ((A ⊗ B) ⊗ D) E v ≫ (α_ E (A ⊗ B) D).inv ≫ (α_ E A B).inv ▷ D

def Cyclic (u : FieldFour F) : Prop :=
  ∀ a b d e v, u a b d e v + u e a b d (shift F a b d e p v) = 0

theorem cut (v : 𝟙_ C ⟶ objectFive F a b d e s) (h : a.1 = 0) :
    ∃ w : 𝟙_ C ⟶ objectFour F b d e s,
      putFour F (merge a b) d e s (v ≫ edge0 F a b d e s) = putFour F b d e s w ∧
      putFour F (merge s a) b d e (edge4 F p a b d e s v) =
        putFour F s b d e (shift F b d e s p w) := by
  obtain ⟨u,hu⟩ := empty_slot F _ h
  rw [change0 F a b d e s v (drop_left F a b hu),change4 F a b d e s v p (drop_right F s a hu)]
  refine ⟨_,rfl,?_⟩
  rw [shift,rotateForm_natural_first]
  congr 1
  monoidal

end CatLib.Frobenius.Disk
