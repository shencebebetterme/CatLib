/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:59:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Drinfeld

/-! # Convolution cancellation and self-duality -/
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

variable (a b c : Element T)

omit [MonoidalCategory C] [IsBimonad T] [RigidCategory C] in
section

theorem star_assoc : star (star a b) c = star a (star b c) := by
  apply sharp_inj
  simp only [sharp_star,assoc]

@[simp] theorem star_left : star T.η a = a := by
  apply sharp_inj
  rw [sharp_star,sharp_eta,comp_id]

@[simp] theorem star_right : star a T.η = a := by
  apply sharp_inj
  rw [sharp_star,sharp_eta,id_comp]

theorem star_inverse : Inverse a b ↔ star b a = T.η := by
  rw [inverse_iff,← sharp_inj.eq_iff (a := star b a),sharp_star,sharp_eta]

theorem star_cancel (h : Invertible a) : star a b = star a c ↔ b = c := by
  have := (invertible_iff _).mp h
  rw [← sharp_inj.eq_iff (a := star a b),sharp_star,sharp_star,cancel_mono,sharp_inj.eq_iff]

theorem cancel_star (h : Invertible a) : star b a = star c a ↔ b = c := by
  have := (invertible_iff _).mp h
  rw [← sharp_inj.eq_iff (a := star b a),sharp_star,sharp_star,cancel_epi,sharp_inj.eq_iff]

end

theorem anti_unit : antipode l r T.η = T.η := by
  let := preferred l r
  apply sharp_inj
  ext M
  apply (rightAdjointMateEquiv M.A M.A).injective
  rw [rightAdjointMateEquiv_apply,mate,sharp_eta,NatTrans.id_app,NatTrans.id_app,
    rightAdjointMateEquiv_apply]
  exact (rightAdjointMate_id (X := M.A)).symm

theorem anti_invertible (h : Invertible a) : Invertible (antipode l r a) := by
  obtain ⟨b,t,u⟩ := h
  rw [star_inverse] at t u
  refine ⟨antipode l r b,?_⟩
  rw [star_inverse,star_inverse,← anti,← anti,t,u,anti_unit]
  exact ⟨rfl,rfl⟩

theorem selfDual (v : R.Twist) :
    v.SelfDual l ↔ antipode l r v.θ = v.θ := by
  let := preferred l r
  rw [RMatrix.selfDual_iff]
  constructor
  · intro t
    apply sharp_inj
    ext M
    apply (rightAdjointMateEquiv M.A M.A).injective
    rw [rightAdjointMateEquiv_apply,mate,rightAdjointMateEquiv_apply]
    exact (t M).symm
  · intro h M
    have e := mate l r v.θ M
    rw [h] at e
    exact e

end CatLib.Bimonad.Sovereign
