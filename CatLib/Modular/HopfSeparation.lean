/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:51:57 +08:00
-/
module

public import CatLib.Modular.RibbonModularRelation
public import CatLib.Modular.VerlindeOver
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Distinct characters from nonsingularity of the Hopf-link matrix -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped Classical MatrixGroups

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [RigidCategory A]
    [Abelian A] [Linear ℂ A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]
    [fl : Fintype (SimpleClass A)] (r : RibbonStructure A) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass A
local notation "GL₁" => GL L ℂ

/-- The unnormalized positive Hopf-link matrix of a modular category as an invertible matrix. -/
def ribbonHopfGL : GL₁ := GeneralLinearGroup.mkOfDetNeZero (r.sMatrix ℂ) (by
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  cases Subsingleton.elim fl (Fintype.ofFinite L)
  exact hm)

include hm in
/-- Nonsingularity distinguishes the normalized Hopf-link characters. -/
theorem hopfLinkCharacter_injective_of_isModular : Function.Injective (hopfLinkCharacter r) := by
  let := FusionCategory.ofExisting ℂ A
  exact hopfLinkCharacterOver_injective_of_isModular ℂ r hm

end CatLib.FusionCenter
