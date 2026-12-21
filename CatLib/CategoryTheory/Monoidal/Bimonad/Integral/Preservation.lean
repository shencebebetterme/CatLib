/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:13:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Identify

/-! # Universal integrals are preserved by the adjunction bijection -/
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

variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T)
variable {X Y : C}

variable {J K : C ⥤ C}

variable [T.toFunctor.ReflectsIsomorphisms]
    (hl : LeftModule.HasPreserved T) (hr : RightModule.HasPreserved T)
    (A : J ⊣ prefixDual K)

include l r hl hr

theorem universal_right (c : T.toFunctor ⟶ J) (hc : Universal (Left T) c) :
    Universal (Right T) (toRightIntegral r (dualCounit A.counit) c) := by
  obtain ⟨I,H,v,w,hv,hw,⟨p⟩,_⟩ := integrals T l r hl hr
  let i := hv.compare hc
  let j := identifyRight I H A p i
  have := Functor.isEquivalence_of_iso i
  have := A.isEquivalence_right_of_isEquivalence_left
  have t := hw.change j (fun X => post_right T (j.hom.app X) _ (hw.1 X))
  let u := w ≫ j.hom
  obtain ⟨f,e,_⟩ := hc.2 (toLeftIntegral l A.unit u) (transport_left l _ u t.1)
  obtain ⟨s,q⟩ := scalarR r (dualCounit A.counit) c f
  rw [e,round_right l r _ _ _ (adj_right A)] at q
  exact t.split (from_left r A.counit c hc.1) s q

theorem universal_left (d : T.toFunctor ⟶ K) (hd : Universal (Right T) d) :
    Universal (Left T) (toLeftIntegral l A.unit d) := by
  obtain ⟨I,H,v,w,hv,hw,_,⟨p⟩⟩ := integrals T l r hl hr
  let i := hw.compare hd
  let j := identifyLeft I H A p i
  have := Functor.isEquivalence_of_iso j
  have t := hv.change j (fun X => post_left T (j.hom.app X) _ (hv.1 X))
  let u := v ≫ j.hom
  obtain ⟨f,e,_⟩ := hd.2 (toRightIntegral r (dualCounit A.counit) u)
    (from_left r _ u t.1)
  obtain ⟨s,q⟩ := scalarL l A.unit d f
  rw [e,round_left l r _ _ _ (adj_left A)] at q
  exact t.split (transport_left l A.unit d hd.1) s q

/-- Proposition 5.7 for any adjunction, with the assumptions of Theorem 5.3. -/
theorem preserves_universal (c : { c : T.toFunctor ⟶ J // Left T c }) :
    Universal (Left T) c.val ↔ Universal (Right T) (bijection l r A c).val := by
  refine ⟨universal_right l r hl hr A c.val,fun h => ?_⟩
  have e := universal_left l r hl hr A _ h
  change Universal (Left T) ((bijection l r A).symm (bijection l r A c)).val at e
  rwa [Equiv.symm_apply_apply] at e

end CatLib.Bimonad.Integral
