/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:11:55 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalTwo.Complement
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization

/-! # The exceptional braided factorization of E₇ at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Two
open CategoryTheory DynkinType MonoidalCategory ClosedSimpleClasses FusionCenter Finset Real
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
local notation "U" => W E₇ 2
local notation "M" => quantumModel E₇ 2
local notation "R" => RibbonCategory.ribbon (C:=U)
local notation "Sub" => ClosedSimpleClasses ℂ U
attribute [local instance] numbered

open SlTwo.SU2 DeligneTensorProduct
attribute [local instance] fusionProductCategory productBraiding

/-- Gannon–Schopieray, equation (28), with the original braidings on both factors. -/
theorem factorization :
    Nonempty (LinearBraidedEquivalence ℂ U (FusionProduct ℂ (EvenPart 3) (W (.C 2) 1))) := by
  obtain ⟨S,e,a,nd,o,m⟩ := Fibonacci.golden_numbering (index 3) (fp 3)
  have c := (S.nondegenerate_centralizer_iff nd).mpr (M).nondegenerate
  have size : S.centralizer.fpDim = 4 := by
    have h := S.fpDim_mul_centralizer_of_nondegenerate nd
    rw [a,total] at h
    exact mul_left_cancel₀ (by positivity) h
  have rank : Nat.card (SimpleClass S.centralizer.Category) = 3 := by
    have h : Nat.card (SimpleClass U) = 6 := by rw [← Nat.card_congr index,Nat.card_fin]
    rw [← Nat.card_congr (S.multiplicationEquiv nd),Nat.card_prod,← Nat.card_congr e,Nat.card_fin] at h
    omega
  obtain ⟨E⟩ := adjoint S e o m
  obtain ⟨F⟩ := ising S.centralizer c size rank
  have b := nd.of_equivalence E.equiv.functor
  let g := Witt.tensorCongr (X:=Witt.ofCategory ℂ S.Category nd)
    (Y:=Witt.ofCategory ℂ S.centralizer.Category c) (X':=Witt.ofCategory ℂ (EvenPart 3) b)
    (Y':=symplectic) E F
  exact ⟨(S.mugerBraidedEquivalence nd).symm.trans g⟩

end CatLib.WZW.TypeE7.Two
