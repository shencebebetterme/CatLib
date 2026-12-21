/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:03:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Formula

/-! # Inverse crossing on the free algebra -/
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

variable (R : RMatrix T)

omit [RigidCategory C] in
theorem inverse_braid (S : Exchange T) (e : R.R.Inverse S) (M N : T.Algebra) :
    letI := R.braiding
    (β_ M N).inv.f = S.sharp.app N M := by
  let := R.braiding
  have : IsIso (R.R.sharp.app M N) := (R.R.invertible_iff.mp R.invertible) M N
  apply (cancel_epi (R.R.sharp.app M N)).mp
  rw [(R.R.inverse_iff S).mp e]
  exact congrArg T.forget.map (β_ M N).hom_inv_id

theorem inverse_D (M : T.Algebra) :
    letI := preferred l r
    letI := R.braiding
    η_ (M.Aᘁ) ((M.Aᘁ)ᘁ) ≫ (M.Aᘁ) ◁ (drinfeldIso M).inv.f =
      η_ M.A (M.Aᘁ) ≫ (β_ (Mᘁ) M).inv.f := by
  let := preferred l r
  let := R.braiding
  have t : η_ (Mᘁ) ((Mᘁ)ᘁ) ≫ (Mᘁ) ◁ (drinfeldIso M).inv =
      η_ M (Mᘁ) ≫ (β_ (Mᘁ) M).inv :=
    rightDualIso_coevaluation (RightRigidCategory.rightDual (Mᘁ)).exact
      (BraidedCategory.exactPairing_swap M (Mᘁ))
  exact congrArg T.forget.map t

theorem free_inverse (S : Exchange T) (e : R.R.Inverse S) (X : C) :
    letI := preferred l r
    letI := R.braiding
    let M := T.free.obj X
    η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (((T.η.app X)ᘁ)ᘁ ≫ (drinfeldIso M).inv.f) =
      η_ (T.obj X) ((T.obj X)ᘁ) ≫ S.app (T.obj X) ((T.obj X)ᘁ) ≫
        (l.app X ⊗ₘ T.μ.app X) := by
  let := preferred l r
  let := R.braiding
  let M := T.free.obj X
  dsimp only
  erw [whiskerLeft_comp,← assoc,coevaluation_comp_rightAdjointMate ((T.η.app X)ᘁ),
    assoc ((η_ _ _)),← whisker_exchange,← assoc,inverse_D l r R M,
    inverse_braid R S e]
  change (η_ (T.obj X) ((T.obj X)ᘁ) ≫ S.app (T.obj X) ((T.obj X)ᘁ) ≫
    (l.action (T.free.obj X) ⊗ₘ T.μ.app X)) ≫ (T.η.app X)ᘁ ▷ (T.obj X) = _
  rw [assoc,assoc,← tensorHom_id,tensorHom_comp_tensorHom,l.recover,comp_id]

theorem inverse_app (w : Element T) (h : Inverse (drinfeld l r p R) w) (M : T.Algebra) :
    letI := preferred l r
    letI := R.braiding
    w.sharp.app M = p.iso.hom.app M.A ≫ (drinfeldIso M).inv.f := by
  let := preferred l r
  let := R.braiding
  have := (invertible_iff _).mp (drinfeld_invertible l r p R)
  apply (cancel_epi ((drinfeld l r p R).sharp.app M)).mp
  rw [← assoc,drinfeld_app]
  exact (NatTrans.congr_app ((inverse_iff _ _).mp h) M).trans
    (congrArg T.forget.map (drinfeldIso M).hom_inv_id).symm


def unbend (X Y : C) (f : 𝟙_ C ⟶ (Xᘁ) ⊗ Y) : ((Xᘁ)ᘁ) ⟶ Y :=
  (ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ C) (Xᘁ) ((Xᘁ)ᘁ) Y).symm f

theorem unbend_cup (X Y : C) (f : ((Xᘁ)ᘁ) ⟶ Y) :
    unbend X Y (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ f) = f := by
  rw [unbend,tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,Iso.inv_hom_id_assoc]

/-- Proposition 8.11(c), for any inverse exchange and any convolution inverse. -/
theorem explicit_inverse (S : Exchange T) (e : R.R.Inverse S)
    (w : Element T) (h : Inverse (drinfeld l r p R) w) (X : C) :
    w.app X = p.iso.hom.app X ≫ unbend X (T.obj X)
      (η_ (T.obj X) ((T.obj X)ᘁ) ≫ S.app (T.obj X) ((T.obj X)ᘁ) ≫
        (l.app X ⊗ₘ T.μ.app X)) := by
  let := preferred l r
  let := R.braiding
  have t : w.app X = T.η.app X ≫ w.sharp.app (T.free.obj X) :=
    congrArg (fun b : Element T => b.app X) (flat_sharp w).symm
  erw [t,inverse_app l r p R w h,← free_inverse l r R S e,unbend_cup,
    p.iso.hom.naturality_assoc (T.η.app X)]
  rfl

end CatLib.Bimonad.Sovereign
