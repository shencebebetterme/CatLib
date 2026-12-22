/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:43:42 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Center
public import CatLib.Models.WZW.ExceptionalThree.LevelFour

/-! # A pseudo-unitary fusion category with center G₂ at level three times SU(2) at level four -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
open SlTwo.SU2
open Finset

abbrev four := wittModel 4

theorem cancellation : Witt.classOf ambient + Witt.classOf four = 0 := by
  rw [Four.witt]
  exact centerA.add.trans (@Witt.center_zero ℂ _ _ _ IX _ xuFusion)

theorem witness :
    ∃ (V : Type 1) (_ : Category.{0} V) (_ : FusionCategory ℂ V),
      IsPseudoUnitary V ∧ Nonempty (Witt.Product ambient four (Witt.center ℂ V)) := by
  have h : Witt.classOf (ambient.tensor four) = 0 :=
    (ambient.tensorProduct four).add.symm.trans cancellation
  obtain ⟨V,c,f,⟨e⟩⟩ := (Witt.class_eq_zero_iff_isCenter _).mp h
  let p := (ambient.tensorProduct four).postcompose (Z':=Witt.center ℂ V) e
  refine ⟨V,c,f,(pseudoUnitary_center_iff V).mp (p.pseudoUnitary ?_ ?_),⟨p⟩⟩
  · exact pseudoUnitary_iff_positiveRibbon.mpr ⟨_,positiveRibbon⟩
  · exact pseudoUnitary_iff_positiveRibbon.mpr ⟨_,standard_positive 4⟩

end CatLib.WZW.ExceptionalThree
