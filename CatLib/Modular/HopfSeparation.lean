/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:51:57 +08:00
-/
module

public import CatLib.Modular.RibbonModularRelation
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
  let s := ribbonHopfGL r hm
  intro i j eq
  by_contra ne
  have proportional (k : L) : ribbonSimpleDimension r j * s.val i k =
      ribbonSimpleDimension r i * s.val j k := by
    have ev := DFunLike.congr_fun eq (GrothendieckRing.of k.rep)
    simp only [hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimension] at ev
    rw [div_eq_div_iff (ribbonSimpleDimension_ne_zero r i) (ribbonSimpleDimension_ne_zero r j)] at ev
    exact (mul_comm _ _).trans (ev.trans (mul_comm _ _))
  have e : ribbonSimpleDimension r j * ((s.val*s.inv) i i) =
      ribbonSimpleDimension r i * ((s.val*s.inv) j i) := by
    simp only [Matrix.mul_apply,Finset.mul_sum,←mul_assoc,proportional]
  rw [s.val_inv,Matrix.one_apply_eq,Matrix.one_apply_ne (Ne.symm ne),mul_one,mul_zero] at e
  exact ribbonSimpleDimension_ne_zero r j e

end CatLib.FusionCenter
