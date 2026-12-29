/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:52:16 +08:00
-/
module

public import Mathlib.Algebra.Torsor.Basic

/-! # Transport of torsor structures along equivalences -/

@[expose] public section
noncomputable section
namespace CatLib

/-- Transport both the group acting by translations and the points.
Differences transform by the inverse group map. -/
@[instance_reducible] def pullbackAddTorsorOfEquiv {A B X Y : Type*}
    [AddGroup A] [AddGroup B] (φ : A ≃+ B) (e : X ≃ Y) (t : AddTorsor B Y) :
    AddTorsor A X := by
  letI := t
  exact {
    nonempty := e.nonempty_congr.mpr t.nonempty
    vadd := fun a x => e.symm (φ a +ᵥ e x)
    vsub := fun x y => φ.symm (e x -ᵥ e y)
    zero_vadd := fun x => by
      change e.symm (φ 0 +ᵥ e x) = x
      rw [map_zero, zero_vadd, Equiv.symm_apply_apply]
    add_vadd := fun a b x => by
      change e.symm (φ (a + b) +ᵥ e x) = e.symm (φ a +ᵥ e (e.symm (φ b +ᵥ e x)))
      rw [map_add, add_vadd, Equiv.apply_symm_apply]
    vsub_vadd' := fun x y => by
      change e.symm (φ (φ.symm (e x -ᵥ e y)) +ᵥ e y) = x
      rw [AddEquiv.apply_symm_apply, vsub_vadd, Equiv.symm_apply_apply]
    vadd_vsub' := fun a x => by
      change φ.symm (e (e.symm (φ a +ᵥ e x)) -ᵥ e x) = a
      rw [Equiv.apply_symm_apply, vadd_vsub, AddEquiv.symm_apply_apply] }

theorem pullbackAddTorsorOfEquiv_vadd_iff {A B X Y : Type*}
    [AddGroup A] [AddGroup B] (φ : A ≃+ B) (e : X ≃ Y) (t : AddTorsor B Y)
    (a : A) (x y : X) :
    (pullbackAddTorsorOfEquiv φ e t).vadd a x = y ↔ t.vadd (φ a) (e x) = e y :=
  e.symm_apply_eq

/-- Transport an additive torsor along a bijection of its point set. -/
@[instance_reducible] def pullbackAddTorsor {A X Y : Type*} [AddGroup A] (e : X ≃ Y)
    (t : AddTorsor A Y) : AddTorsor A X :=
  pullbackAddTorsorOfEquiv (AddEquiv.refl A) e t

/-- A translation action determines subtraction and therefore the entire
torsor. The quotient formulation permits testing on representatives. -/
theorem addTorsor_ext_of_quotient {A X : Type*} [AddGroup A] {s : Setoid X}
    {T U : AddTorsor A (Quotient s)}
    (h : ∀ (a : A) (x y : X),
      T.vadd a (Quotient.mk s x) = Quotient.mk s y ↔
      U.vadd a (Quotient.mk s x) = Quotient.mk s y) :
    T = U := by
  have ha : T.vadd = U.vadd := by
    funext a p
    obtain ⟨x,rfl⟩ := Quotient.exists_rep p
    obtain ⟨y,e⟩ := Quotient.exists_rep (U.vadd a (Quotient.mk s x))
    exact ((h a x y).mpr e.symm).trans e
  have hs : T.vsub = U.vsub := by
    funext x y
    have e := T.vsub_vadd' x y
    have eq : U.vadd (T.vsub x y) y = x :=
      (congrFun (congrFun ha (T.vsub x y)) y).symm.trans e
    exact (U.vadd_vsub' (T.vsub x y) y).symm.trans (congrArg (U.vsub · y) eq)
  rcases T with @⟨@⟨@⟨⟨t⟩,_⟩,_⟩,⟨d⟩,_,_,_⟩
  rcases U with @⟨@⟨@⟨⟨u⟩,_⟩,_⟩,⟨f⟩,_,_,_⟩
  change t = u at ha
  change d = f at hs
  subst u
  subst f
  rfl

end CatLib
