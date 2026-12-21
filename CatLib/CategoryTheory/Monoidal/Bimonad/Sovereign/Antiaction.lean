/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:52:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Grouplike
public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Square
public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Duality

/-! # The antipode on elements and inverses of grouplike elements -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

variable (a b : Element T)

def transpose : T.forget ⟶ T.forget :=
  letI := preferred l r
  { app M := (rightAdjointMateEquiv M.A M.A).symm (a.sharp.app (Mᘁ))
    naturality := by
      intro M N f
      apply (rightAdjointMateEquiv M.A N.A).injective
      simp only [rightAdjointMateEquiv_apply,comp_rightAdjointMate]
      erw [← rightAdjointMateEquiv_apply,Equiv.apply_symm_apply,
        ← rightAdjointMateEquiv_apply ((rightAdjointMateEquiv M.A M.A).symm _),
        Equiv.apply_symm_apply]
      exact (a.sharp.naturality (fᘁ)).symm }

def antipode : Element T := flat (transpose l r a)

theorem mate (M : T.Algebra) :
    letI := preferred l r
    ((antipode l r a).sharp.app M)ᘁ = a.sharp.app (Mᘁ) := by
  let := preferred l r
  rw [antipode,sharp_flat,← rightAdjointMateEquiv_apply]
  exact (rightAdjointMateEquiv M.A M.A).apply_symm_apply _

theorem anti : antipode l r (star a b) = star (antipode l r b) (antipode l r a) := by
  let := preferred l r
  apply sharp_inj
  ext M
  apply (rightAdjointMateEquiv M.A M.A).injective
  rw [rightAdjointMateEquiv_apply,mate,sharp_star,sharp_star,NatTrans.comp_app,
    NatTrans.comp_app,rightAdjointMateEquiv_apply,comp_rightAdjointMate,mate,mate]

omit l r in
private theorem dual_inverse {X : C} (e g : X ⟶ X)
    (h : η_ X (Xᘁ) ≫ (e ⊗ₘ gᘁ) = η_ X (Xᘁ))
    (t : (gᘁ ⊗ₘ e) ≫ ε_ X (Xᘁ) = ε_ X (Xᘁ)) :
    g ≫ e = 𝟙 X ∧ e ≫ g = 𝟙 X := by
  constructor
  · apply Integral.cupLeft (Y := Xᘁ)
    rw [comp_whiskerRight,← assoc,← coevaluation_comp_rightAdjointMate,
      assoc,whisker_exchange,← tensorHom_def,h,id_whiskerRight,comp_id]
  · rw [tensorHom_def,assoc,← rightAdjointMate_comp_evaluation,
      ← assoc,← comp_whiskerRight,← comp_rightAdjointMate] at t
    have u := congrArg (tensorRightHomEquiv _ X (Xᘁ) _) t
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation] at u
    apply (rightAdjointMateEquiv X X).injective
    rw [rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply]
    apply (cancel_mono (λ_ _).inv).mp
    rw [u,← tensorRightHomEquiv_whiskerRight_comp_evaluation,
      rightAdjointMate_id,id_whiskerRight,id_comp]

theorem inverse (h : Grouplike a) :
    Inverse a (antipode l r a) ∧ Inverse (antipode l r a) a := by
  let := preferred l r
  obtain ⟨w,t⟩ := (grouplike_iff a).mp h
  have d (M : T.Algebra) := dual_inverse (X := M.A) (a.sharp.app M) ((antipode l r a).sharp.app M)
    (by
      have e := a.sharp.naturality (η_ M (Mᘁ))
      rw [w,t,id_comp] at e
      erw [mate]
      exact e)
    (by
      have e := a.sharp.naturality (ε_ M (Mᘁ))
      rw [w,t,comp_id] at e
      erw [mate]
      exact e.symm)
  rw [inverse_iff,inverse_iff]
  exact ⟨NatTrans.ext (funext fun M => (d M).2),NatTrans.ext (funext fun M => (d M).1)⟩

include l r in
theorem invertible (h : Grouplike a) : Invertible a :=
  ⟨antipode l r a,inverse l r a h⟩

end CatLib.Bimonad.Sovereign
