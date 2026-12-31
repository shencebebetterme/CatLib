/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:46:35 +08:00
-/
import AnabelianGeometry.RiemannExistence.Assembly.Main
import CatLib.FusionCategory.Frobenius.ComplexWitt

/-! # Connected finite covers from Riemann existence -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

open Polynomial

variable {A S : Type} [CommRing A] [CommRing S] [Algebra ℂ A] [Algebra ℂ S]
    [Algebra A S] [IsScalarTower ℂ A S]

omit [Algebra A S] [IsScalarTower ℂ A S] in
theorem idempotent (p : C(Pts S, Pts A)) {f : C(Pts S, ℂ)} (hf : f * f = f) :
    f ∈ IntFun p := by
  refine ⟨X * (X - 1),monic_X.mul (by simpa using (monic_X_sub_C (1:A))),?_⟩
  rw [eval₂_mul,eval₂_sub,eval₂_X,eval₂_one,mul_sub,mul_one,hf,sub_self]

variable (A S) [Algebra.Smooth ℂ A] [Module.Finite A S] [Algebra.Etale A S] [IsDomain S]

include A

/-- Continuous idempotents come from global algebraic functions. -/
theorem connected : ConnectedSpace (Pts S) := by
  obtain ⟨inj,surj⟩ := riemannExistence_holds.2.2 A S inferInstance inferInstance
  let i := pull (ContinuousMap.id (Pts S))
  have ne : Nonempty (Pts S) := by
    by_contra! h
    exact zero_ne_one (inj (show i 0 = i 1 by ext x; exact isEmptyElim x))
  suffices PreconnectedSpace (Pts S) from { toPreconnectedSpace := this, toNonempty := ne }
  apply preconnectedSpace_iff_clopen.mpr
  intro u hu
  let f : C(Pts S, ℂ) := ⟨u.indicator (fun _ => 1),hu.continuous_indicator continuous_const⟩
  have hf : f * f = f := by
    ext x
    by_cases h : x ∈ u <;> simp [f,h]
  obtain ⟨b,hb⟩ := (surj f).mp (idempotent _ hf)
  change i b = f at hb
  have eq : b * (b - 1) = 0 := inj (show i (b*(b-1)) = i 0 by
    rw [map_mul,map_sub,map_one,map_zero,hb,mul_sub,mul_one,hf,sub_self])
  rcases mul_eq_zero.mp eq with z|z
  · left
    rw [z,map_zero] at hb
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have e := DFunLike.congr_fun hb x
    simp [f,hx] at e
  right
  rw [sub_eq_zero.mp z,map_one] at hb
  refine eq_univ_of_forall fun x => ?_
  by_contra h
  have e := DFunLike.congr_fun hb x
  simp [f,h] at e

open Lean in
run_cmd do
  for name in [``connected] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
