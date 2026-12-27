/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:41:39 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndUniversal
public import CatLib.FusionCategory.MultifusionDual
public import CatLib.TensorCategory.DavydovYetter.Semisimplicity

/-! # Automatic right exactness for semisimple relative endomorphisms

The uniqueness comparison for a relative product of central endomorphism
categories asks that tensoring preserve finite colimits. In characteristic
zero with a semisimple composite, this follows for *every* realization:
comparison with the relative center identifies its underlying category
as semisimple.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory Limits
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd endLeftAction endRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C D E : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [FiniteMultitensorCategory k D] [MultifusionCategory k E]
    {M : FiniteBimoduleCategory.{v,v} k C D} {N : FiniteBimoduleCategory.{v,v} k D E}
    {P : FiniteBimoduleCategory.{v,v} k C E}
    (T : BimoduleTensorProduct.{v,v} k C D E M.carrier N.carrier P.carrier)
    (hd : IsIndecomposableMultitensorCategory D)
    (s : ∀ p : P.carrier, IsFiniteSemisimple p)
    {Q : Type v} [Category.{v} Q] [Abelian Q] [Linear k Q]
    (R : RelativeDeligneTensorProduct.{v,v} (C := Center D) (M := M.endCat) (N := N.endCat)
      (P := Q) k)

include T hd s R in
theorem endTensorProduct_target_exact (H : Q ⥤ Q) [H.Additive] :
    PreservesFiniteLimits H ∧ PreservesFiniteColimits H := by
  let d := DualModuleCategory.multifusionOfSemisimple (C := C) k s
  let := d.rigid
  let := d.abelian
  let := d.monoidalPreadditive
  let := MultifusionCategory.reverseTensor k E
  let e := R.comparison (endTensorProduct T hd)
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h : ∀ X : P.endCat, IsFiniteSemisimple X :=
    (DavydovYetter.Bar.multifusion_center k P.rightActionDual).semisimple
  let (X : Q) : Projective X := projective_of_semisimple (isFiniteSemisimple_of_equivalence e h) X
  exact exact_of_all_projective H

end CatLib.FiniteBimoduleCategory
