/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:42:23 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.TurnEntry

/-! # Summing the rotated entries over the missing simple index
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)

theorem turn_sum (a k j : I) :
    ∑ i, turnEntry (R a).rep (R k).rep (R i).rep (R j).rep =
      split (R a).rep (R k).rep (R j).rep := by
  let := Fintype.ofEquiv I R
  obtain ⟨p,⟨_,hp⟩,_⟩ := (Unitary.pseudoUnitary C).existsUnique_positivePivot
  let t := R.symm (fusionDualClass ℂ (R j))
  have h : R t = fusionDualClass ℂ (R j) := R.apply_symm_apply _
  rw [Fintype.sum_eq_single t]
  · let := simple_rightDual ℂ (R t).rep
    have e : SimpleClass.of ((R t).repᘁ : C) = SimpleClass.of (R j).rep := by
      change fusionDualClass ℂ (R t) = _
      rw [h,fusionDualClass_involutive ℂ _,(R j).of_rep]
    exact turn_iso p (hp _) (hp _) _ (hp _) (SimpleClass.of_eq_iff.mp e).some
  intro i hi
  let := simple_rightDual ℂ (R i).rep
  apply turn_zero
  intro u
  have e : fusionDualClass ℂ (R i) = R j :=
    (SimpleClass.of_eq_iff.mpr u).trans (R j).of_rep
  exact hi (R.injective (by rw [h,← e,fusionDualClass_involutive ℂ _]))

end CatLib.LongoRehren
