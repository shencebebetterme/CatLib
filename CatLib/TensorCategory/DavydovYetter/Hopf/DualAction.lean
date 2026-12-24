/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:45:49 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Action

/-! # The reversed convolution representation on a relative central object
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)
open WithConv QuantumDouble
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "F" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] finiteReverseDual
local notation "N" => fromCentral k H
local notation "δ" => coefficient k H

/-- The opposite dual acts on the actual underlying vector space of a
central coefficient. -/
def dualAction (V : RelativeCenter (forgetFinite k H)) : A →ₐ[k] Module.End k V.1 :=
  (((coaction k H V).toCoopposite.underlyingEquiv).conjAlgEquiv k).toAlgHom.comp
    (RestrictScalars.lsmul k (A) ((N) V).obj)

theorem dualAction_apply (V : RelativeCenter (forgetFinite k H)) (f : A) (v : V.1) :
    dualAction k H V f v =
      contractLeft V.1 (show H →ₗ[k] k from f.ofConv) ((δ) V v) := by
  let e := (coaction k H V).toCoopposite.underlyingEquiv
  let φ : H →ₗ[k] k := f.ofConv
  obtain ⟨x,rfl⟩ := e.surjective v
  change e (f • e.symm (e x)) = contractLeft V.1 φ ((coaction k H V).coact (e x))
  rw [LinearEquiv.symm_apply_apply]
  have h : e.toLinearMap.lTensor H (((N) V).leftCoaction.coact x) =
      (coaction k H V).coact (e x) := (coaction k H V).underlyingEquiv_leftCoact x
  rw [← h, contractLeft_lTensor, ← contract_left k H ((N) V) f]
  rfl

theorem dualAction_comm {V W : RelativeCenter (forgetFinite k H)} (t : V ⟶ W) (f : A) (v : V.1) :
    t.f.hom.hom (dualAction k H V f v) = dualAction k H W f (t.f.hom.hom v) := by
  rw [dualAction_apply, dualAction_apply, ← (comm_iff k H t.f).mp t.comm, contractLeft_lTensor]

/-- The dual action detects morphisms of the relative center. -/
theorem comm_iff_action {V W : RelativeCenter (forgetFinite k H)} (t : V.1 ⟶ W.1) :
    (∀ X, t ▷ (U).obj X ≫ (W.2.β X).hom = (V.2.β X).hom ≫ (U).obj X ◁ t) ↔
      ∀ (f : A) (v : V.1),
        t.hom.hom (dualAction k H V f v) = dualAction k H W f (t.hom.hom v) := by
  refine ⟨fun h => dualAction_comm k H (V := V) (W := W) ⟨t,h⟩, fun h => ?_⟩
  apply (comm_iff k H t).mpr
  intro v
  apply contractLeft_ext
  intro f
  rw [contractLeft_lTensor]
  simpa only [dualAction_apply] using h (toConv f) v

end CatLib.DavydovYetter.Hopf
