/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:35:05 +08:00
-/
module

public import CatLib.GroupTheory.ScalarTwoCocycles
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-! # The action of outer automorphisms on scalar second cohomology -/

@[expose] public section
noncomputable section
namespace CatLib
universe u
variable {G A : Type u} [Group G] [CommGroup A]

instance inner_normal : (MulAut.conj (G := G)).range.Normal where
  conj_mem n hn p := by
    obtain ⟨x,rfl⟩ := hn
    refine ⟨p x,?_⟩
    ext a
    simp [MulAut.conj_apply]

abbrev OuterAut (G : Type*) [Group G] := MulAut G ⧸ (MulAut.conj (G := G)).range

def outer (G : Type*) [Group G] : MulAut G →* OuterAut G :=
  QuotientGroup.mk' _

theorem outer_eq_one (p : MulAut G) :
    outer G p = 1 ↔ ∃ x : G, p = MulAut.conj x := by
  rw [outer,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  exact exists_congr fun _ => eq_comm

namespace ScalarCocycle

theorem pull_congr (p : MulAut G) {j l : scalarCocycles G A}
    (h : classes G A j = classes G A l) :
    classes G A (pull p j) = classes G A (pull p l) := by
  obtain ⟨s,h⟩ := (classes_eq_iff j l).mp h
  apply (classes_eq_iff _ _).mpr
  refine ⟨fun a => s (p a),fun a b => ?_⟩
  dsimp only
  rw [map_mul]
  exact h _ _

theorem pull_inner (x : G) (j : scalarCocycles G A) :
    classes G A (pull (MulAut.conj x) j) = classes G A j := by
  let p := MulAut.conj x
  have e (a : G) : p a * x = x * a := by simp [p,mul_assoc]
  have h (a b c : G) : j.val (a*b) c * j.val a b = j.val b c * j.val a (b*c) := law j a b c
  apply (classes_eq_iff _ _).mpr
  refine ⟨fun a => j.val (p a) x / j.val x a, fun a b => ?_⟩
  have u := h (p a) (p b) x
  rw [e] at u
  have v := h (p a) x b
  rw [e] at v
  change j.val (p a) (p b) * (j.val (p (a*b)) x / j.val x (a*b)) = _
  rw [map_mul,← mul_div_assoc,mul_comm _ (j.val (p a * p b) x),u,
    show j.val (p a) (x*b) = _ from eq_div_iff_mul_eq'.mpr ((mul_comm _ _).trans v.symm),
    show j.val (x*a) b = _ from eq_div_iff_mul_eq'.mpr (h x a b)]
  simp only [div_eq_mul_inv]
  refine Eq.trans ?_ (inv_mul_cancel_left (j.val x (a*b)) _)
  ac_rfl

def onClasses (p : MulAut G) (c : ScalarH2 G A) : ScalarH2 G A :=
  classes G A (pull p⁻¹ (Function.surjInv classes_surjective c))

theorem onClasses_apply (p : MulAut G) (j : scalarCocycles G A) :
    onClasses p (classes G A j) = classes G A (pull p⁻¹ j) :=
  pull_congr _ (Function.surjInv_eq classes_surjective _)

def action (G A : Type u) [Group G] [CommGroup A] : MulAut G →* MulAut (ScalarH2 G A) :=
  MonoidHom.mk' (fun p => {
    toFun := onClasses p
    invFun := onClasses p⁻¹
    left_inv := by
      intro c
      obtain ⟨j,rfl⟩ := classes_surjective c
      rw [onClasses_apply,onClasses_apply]
      apply congrArg
      apply Subtype.ext
      funext a b
      simp [pull]
    right_inv := by
      intro c
      obtain ⟨j,rfl⟩ := classes_surjective c
      rw [onClasses_apply,onClasses_apply]
      apply congrArg
      apply Subtype.ext
      funext a b
      simp [pull]
    map_mul' := by
      intro c d
      obtain ⟨j,rfl⟩ := classes_surjective c
      obtain ⟨l,rfl⟩ := classes_surjective d
      rw [← map_mul,onClasses_apply,onClasses_apply,onClasses_apply,← map_mul]
      rfl }) (by
        intro p q
        ext c
        obtain ⟨j,rfl⟩ := classes_surjective c
        change onClasses (p*q) _ = onClasses p (onClasses q _)
        rw [onClasses_apply,onClasses_apply,onClasses_apply,mul_inv_rev]
        rfl)

def outerAction (G A : Type u) [Group G] [CommGroup A] :
    OuterAut G →* MulAut (ScalarH2 G A) :=
  QuotientGroup.lift _ (action G A) (by
    rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker]
    ext c
    obtain ⟨j,rfl⟩ := classes_surjective c
    change onClasses (MulAut.conj x) (classes G A j) = classes G A j
    rw [onClasses_apply,← map_inv,pull_inner])

theorem outerAction_apply (p : MulAut G) (j : scalarCocycles G A) :
    outerAction G A (outer G p) (classes G A j) = classes G A (pull p⁻¹ j) :=
  onClasses_apply p j

end ScalarCocycle
end CatLib
