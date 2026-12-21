/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:43:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Autoequivalence
public import CatLib.CategoryTheory.Monoidal.Bimonad.Projection

/-! # Theorem 5.3 of Bruguières and Virelizier -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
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

variable (T) [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T)

include l r in
/-- Both universal integrals and their inverse equivalences. Only the
coinvariants of Hopf modules are required to exist and be preserved. -/
theorem integrals [T.toFunctor.ReflectsIsomorphisms]
    (hl : LeftModule.HasPreserved T) (hr : RightModule.HasPreserved T) :
    ∃ (I J : C ≌ C) (v : T.toFunctor ⟶ I.functor) (w : T.toFunctor ⟶ J.functor),
      Universal (Left T) v ∧ Universal (Right T) w ∧
      Nonempty (J.inverse ≅ postfixDual I.functor) ∧ Nonempty (I.inverse ≅ prefixDual J.functor) := by
  let := preferred l r
  have p : LeftPreHopf T := by
    intro X
    let := leftOperator_iso (𝟙_ C) (T.free.obj X)
    exact T.forget.map_isIso (leftOperator (𝟙_ C) (T.free.obj X))
  let := (LeftModule.fundamental_pre T p).mpr ⟨inferInstance,hl⟩
  let := (RightModule.fundamental_pre r.rightHopf).mpr ⟨inferInstance,hr⟩
  obtain ⟨v,hv⟩ := universalL T l r
  obtain ⟨w,hw⟩ := universalR T l r
  exact ⟨valueL (anti T),valueR (anti T),v,w,hv,hw,⟨inverseR _⟩,⟨inverseL _⟩⟩

end CatLib.Bimonad.Integral
