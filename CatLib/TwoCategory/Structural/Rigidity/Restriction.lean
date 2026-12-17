/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:21:44 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Restriction of scalar pentagonators and the extension obstruction

For a homomorphism `i : G →* H` we construct the restriction homomorphism
on ordinary fourth cohomology by precomposing inhomogeneous cocycles.
The cokernel receives an obstruction to realizing a given monoidal map
from a fixed source when the target twist may vary.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

universe u

/-- Restrict a scalar pointed model along a grading homomorphism. -/
def restrict {G H A : Type*} [Group G] [Group H] [CommGroup A]
    (i : G →* H) (N : Model H A) : Model G A :=
  Model.twist (pullback_cocycle N.cocycle i) (N.normalized.pullback i)

@[simp] theorem restrict_scalar {G H A : Type*} [Group G] [Group H] [CommGroup A]
    (i : G →* H) (N : Model H A) (a b c d : G) :
    (restrict i N).scalar a b c d = N.scalar (i a) (i b) (i c) (i d) := rfl

/-- The coefficient action on fourth cohomology is trivial. -/
abbrev Fourth (G A : Type u) [Group G] [CommGroup A] :=
  groupCohomology (trivialAssociatorCoefficients G A) 4

variable {G H K A : Type u} [Group G] [Group H] [Group K] [CommGroup A]
  {π ρ : H → H → H → H → A}

theorem mul_cocycle (h : IsFourCocycle π) (r : IsFourCocycle ρ) :
    IsFourCocycle (fun a b c d => π a b c d * ρ a b c d) := by
  intro a b c d e
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    congrArg₂ (· * ·) (h a b c d e) (r a b c d e)

open CategoryTheory groupCohomology in
/-- Multiplying four-cocycles adds their classes in the bar complex. -/
theorem class_mul (h : IsFourCocycle π) (r : IsFourCocycle ρ) :
    (mul_cocycle h r).cohomologyClass = h.cohomologyClass + r.cohomologyClass := by
  unfold IsFourCocycle.cohomologyClass
  rw [← map_add (groupCohomology.π (trivialAssociatorCoefficients H A) 4).hom]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (trivialAssociatorCoefficients H A) 4)).mp
    inferInstance
  erw [iCocycles_mk,map_add,iCocycles_mk,iCocycles_mk]
  rfl

/-- Pull back a representative of an arbitrary fourth cohomology class. -/
def pullClass (i : G →* H) (x : Fourth H A) : Fourth G A :=
  (pullback_cocycle (exists_fourCocycle_of_class x).choose_spec.choose i).cohomologyClass

theorem pullClass_eq (i : G →* H) (h : IsFourCocycle π) :
    pullClass i h.cohomologyClass = (pullback_cocycle h i).cohomologyClass := by
  let s := exists_fourCocycle_of_class h.cohomologyClass
  let r := s.choose_spec.choose
  obtain ⟨j,e⟩ := (r.cohomologyClass_eq_iff h).mp s.choose_spec.choose_spec
  apply ((pullback_cocycle r i).cohomologyClass_eq_iff (pullback_cocycle h i)).mpr
  exact ⟨fun a b c => j (i a) (i b) (i c),fun a b c d => by
    simpa only [fourCoboundary,map_mul] using e (i a) (i b) (i c) (i d)⟩

/-- Pullback of cohomology as an additive homomorphism. -/
def restriction (A : Type u) [CommGroup A] (i : G →* H) : Fourth H A →+ Fourth G A :=
  AddMonoidHom.mk' (pullClass i) (by
    intro x y
    obtain ⟨_,h,rfl⟩ := exists_fourCocycle_of_class x
    obtain ⟨_,r,rfl⟩ := exists_fourCocycle_of_class y
    rw [← class_mul h r,pullClass_eq,pullClass_eq,pullClass_eq]
    exact class_mul (pullback_cocycle h i) (pullback_cocycle r i))

theorem restriction_apply (i : G →* H) (h : IsFourCocycle π) :
    restriction A i h.cohomologyClass = (pullback_cocycle h i).cohomologyClass :=
  pullClass_eq i h

theorem restriction_comp (i : G →* H) (j : H →* K) (x : Fourth K A) :
    restriction A (j.comp i) x = restriction A i (restriction A j x) := by
  obtain ⟨_,h,rfl⟩ := exists_fourCocycle_of_class x
  rw [restriction_apply,restriction_apply,restriction_apply]

@[simp] theorem restriction_id (x : Fourth G A) : restriction A (MonoidHom.id G) x = x := by
  obtain ⟨_,h,rfl⟩ := exists_fourCocycle_of_class x
  rw [restriction_apply]

/-- The obstruction in `coker(H⁴(H,A) → H⁴(G,A))` to extending the twist on G. -/
def obstruction (i : G →* H) (M : Model G A) :
    Fourth G A ⧸ (restriction A i).range :=
  QuotientAddGroup.mk M.cocycle.cohomologyClass

/-- A class in the restriction image is exactly the condition for a
monoidal lift from the given source into some target model. -/
theorem obstruction_zero_iff (i : G →* H) (M : Model G A) :
    obstruction i M = 0 ↔ ∃ N : Model H A, Nonempty (Gauge M N i) := by
  unfold obstruction
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨_,h,n,rfl⟩ := normalized_representative x
    rw [restriction_apply] at hx
    exact ⟨Model.twist h n,(gauge_iff _ _ _).mpr hx.symm⟩
  · rintro ⟨N,e⟩
    exact ⟨N.cocycle.cohomologyClass,
      (restriction_apply i N.cocycle).trans ((gauge_iff _ _ _).mp e).symm⟩

/-- A group retraction makes the restriction split surjective. -/
theorem obstruction_retract (i : G →* H) (r : H →* G) (h : r.comp i = MonoidHom.id G)
    (M : Model G A) : obstruction i M = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨restriction A r M.cocycle.cohomologyClass,by
    rw [← restriction_comp,h,restriction_id]⟩

end CatLib.TwoCategory.Structural.Rigidity
