/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:40:20 +08:00
-/
module

public import CatLib.TensorCategory.Center.RestrictPicardModule
public import CatLib.TensorCategory.Center.PicardCrossedModule

/-! # Twisting a Picard module and conjugating its center symmetry -/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
open BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] (M : PicardModule k C) (g : LinearBraidedEquivalence k C C)
local notation "H" => M.morita.transport.equiv.functor
local notation "e" => g.equiv.functor
set_option quotPrecheck false
local notation "V" => (M.pull (e)).morita.transport.equiv.functor
local notation "Zf" => mapEquivalence (e)
local notation "ind" => braidedInductionHom k C

theorem intertwine :
    of M.morita.transport * (ind) (of g) =
      (ind) (of g) * of (M.pull (e)).morita.transport := by
  change of M.morita.transport * of (linearMapEquivalence (k := k) (e)) =
    of (linearMapEquivalence (k := k) (e)) * of (M.pull (e)).morita.transport
  rw [of_mul,of_mul,of_eq_iff]
  apply SectionTransport.cancel_right M ((Zf) ⋙ H) ((V) ⋙ Zf)
  exact (assoc _ _ _).trans <| (M.pull_square (e)).trans <| (assoc _ _ _).trans <|
    ((SectionTransport.natural (e)).symm.whiskerLeft _).trans (assoc _ _ _).symm

/-- Twisting by g means that X acts via g⁻¹(X). -/
abbrev twist : PicardModule k C := M.pull g.symm.equiv.functor

/-- Lemma 4.7 at the level of representatives. -/
theorem twist_symmetry :
    (M.twist g).positiveSymmetry = restrictionAction k C (of g) M.positiveSymmetry := by
  have a := M.intertwine g.symm
  rw [of_symm,map_inv] at a
  apply Subtype.ext
  rw [restrictionAction_val]
  change (of (M.twist g).morita.transport)⁻¹ =
    _ * (of M.morita.transport)⁻¹ * _
  have w : of (M.twist g).morita.transport =
      (ind) (of g) * of M.morita.transport * ((ind) (of g))⁻¹ := by
    rw [mul_assoc,a,mul_inv_cancel_left]
  rw [w,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

theorem twist_class [IsAlgClosed k] :
    PicardClasses.positiveAction k C (of g) (Quotient.mk _ M) = Quotient.mk _ (M.twist g) := by
  apply (PicardClasses.positiveIso k C).injective
  rw [PicardClasses.positiveAction_apply]
  exact (M.twist_symmetry g).symm

end CatLib.PicardModule
