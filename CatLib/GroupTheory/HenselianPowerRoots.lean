/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:57:23 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorLifting
public import Mathlib.RingTheory.Henselian

/-! # Prime-to-characteristic power roots in a Henselian local ring

The derivative of Xⁿ − u is a unit at every root in the residue field
as soon as u and n are units. Hensel's lemma both supplies the lift and
makes it unique over a fixed root in the residue field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open IsLocalRing Polynomial

variable {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (f : R →+* k) (surj : Function.Surjective f)
include surj

private theorem unit_of_ne_zero {x : R} (h : f x ≠ 0) : IsUnit x := by
  rw [← notMem_maximalIdeal,← ker_eq_maximalIdeal f surj,RingHom.mem_ker]
  exact h

theorem surjective_residue_units : Function.Surjective (Units.map f.toMonoidHom) := by
  intro y
  obtain ⟨x,hx⟩ := surj (y : k)
  exact ⟨(unit_of_ne_zero f surj (show f x ≠ 0 by rw [hx]; exact y.ne_zero)).unit,Units.ext hx⟩

theorem liftsPowerRoots_of_henselian [HenselianRing R (maximalIdeal R)]
    {n : ℕ} (hn : (n : k) ≠ 0) :
    LiftsPowerRoots (Units.map f.toMonoidHom) n := by
  intro x y h
  let P : R[X] := X ^ n - C (x : R)
  have monic : P.Monic := monic_X_pow_sub_C _ (by rintro rfl; simp at hn)
  have deriv {z : R} (hz : f z = y) : IsUnit (P.derivative.eval z) := by
    apply unit_of_ne_zero f surj
    simp only [P,derivative_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_natCast,
      eval_pow,eval_X,map_mul,map_pow,map_natCast,hz]
    exact mul_ne_zero hn (pow_ne_zero _ y.ne_zero)
  obtain ⟨z,hz⟩ := surj (y : k)
  have zero : P.eval z ∈ maximalIdeal R := by
    have eq : f (x : R) = (y : k) ^ n := congrArg Units.val h
    rw [← ker_eq_maximalIdeal f surj,RingHom.mem_ker]
    simp [P,hz,eq]
  obtain ⟨a,root,red⟩ := HenselianRing.is_henselian P monic z zero
    ((deriv hz).map (Ideal.Quotient.mk _))
  rw [← ker_eq_maximalIdeal f surj,RingHom.mem_ker,map_sub,sub_eq_zero,hz] at red
  let u := (unit_of_ne_zero f surj (show f a ≠ 0 by rw [red]; exact y.ne_zero)).unit
  have hu : a ^ n = (x : R) := by simpa [IsRoot.def,P,sub_eq_zero] using root
  refine ⟨u,⟨Units.ext red,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hu)⟩,?_⟩
  rintro v ⟨hv,vpow⟩
  apply Units.ext
  change (v : R) = a
  have ev : f (v : R) = y := congrArg Units.val hv
  have pv : (v : R) ^ n = (x : R) := congrArg Units.val vpow
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P) _ root _ (deriv ev)
  · simp [P,pv]
  · rw [← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal,← ker_eq_maximalIdeal f surj,
      RingHom.mem_ker,map_sub,ev,red,sub_self]

end CatLib
