/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:58:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Adjoint
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-! # Drinfeld elements and the bijection between twists and sovereign elements -/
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

def drinfeld : Element T :=
  letI := preferred l r
  letI := R.braiding
  extract l r p (drinfeldNatIso T.Algebra).hom

theorem drinfeld_app (M : T.Algebra) :
    letI := preferred l r
    letI := R.braiding
    (drinfeld l r p R).sharp.app M ≫ p.iso.hom.app M.A = (drinfeldIso M).hom.f := by
  let := preferred l r
  let := R.braiding
  exact extract_app l r p (drinfeldNatIso T.Algebra).hom M

theorem drinfeld_inner : Intertwines l r p (drinfeld l r p R) := by
  let := preferred l r
  let := R.braiding
  exact extracts l r p (drinfeldNatIso T.Algebra).hom

theorem drinfeld_invertible : Invertible (drinfeld l r p R) := by
  let := preferred l r
  let := R.braiding
  rw [invertible_iff,drinfeld,extract,sharp_flat]
  infer_instance

def twistPivotal : R.AlgebraTwist ≃ Structures l r := by
  letI := preferred l r
  letI := R.braiding
  refine ⟨fun v => BraidingTwist.toPivotal v,fun w => pivotalBraidingTwist w,?_,?_⟩
  · intro v
    apply R.algebraTwist_ext
    ext M
    change (((v.θ.hom.app M ≫ (drinfeldIso M).hom) ≫ (drinfeldIso M).inv)).f =
      (v.θ.hom.app M).f
    rw [assoc,Iso.hom_inv_id,comp_id]
  · intro w
    apply pivotal_ext
    intro M
    change ((w.iso.hom.app M ≫ (drinfeldIso M).inv) ≫ (drinfeldIso M).hom).f =
      (w.iso.hom.app M).f
    rw [assoc,Iso.inv_hom_id,comp_id]

/-- Theorem 8.14, first assertion. -/
def twists : R.Twist ≃ Pivot l r p :=
  R.twists.trans ((twistPivotal l r R).trans (pivots l r p).symm)

theorem twists_val (v : R.Twist) :
    (twists l r p R v).val = star (drinfeld l r p R) v.θ := by
  let := preferred l r
  let := R.braiding
  apply sharp_inj
  rw [sharp_star]
  ext M
  apply (cancel_mono (p.iso.hom.app M.A)).mp
  change (extract l r p v.toAlgebra.toPivotal.iso.hom).sharp.app M ≫ p.iso.hom.app M.A =
    (v.θ.sharp.app M ≫ (drinfeld l r p R).sharp.app M) ≫ _
  erw [extract_app,assoc (v.θ.sharp.app M),drinfeld_app]
  rfl

end CatLib.Bimonad.Sovereign
