/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:30:38 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Cover
public import Mathlib.CategoryTheory.Linear.Basic

/-! # The cover projection spans a line

FGS Proposition 2.13(3). The adjunction need only be linear on
the right to identify the line of morphisms from the free object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {P Q V : C} {p : P ⟶ V} {q : Q ⟶ V}
open Module
variable [Preadditive D] {L : D ⥤ C} (a : L ⊣ U)
  (k : Type*) [Field k] [Linear k C] [Linear k D] [U.Linear k]
  (one : finrank k (U.obj V ⟶ U.obj V) = 1)

theorem id_ne_zero_of_line {X : D} (h : finrank k (X ⟶ X) = 1) : 𝟙 X ≠ 0 := by
  intro hz
  let : Subsingleton (X ⟶ X) := subsingleton_of_forall_eq 0 fun f => by
    rw [← id_comp f, hz, zero_comp]
  rw [finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

include one in
theorem split_ne_zero [IsSplitEpi (U.map p)] : p ≠ 0 := by
  intro hz
  apply id_ne_zero_of_line k one
  have e := IsSplitEpi.id (U.map p)
  generalize section_ (U.map p) = s at e
  have e0 : U.map (0 : P ⟶ V) = 0 := by simpa using U.map_smul (0 : k) p
  rw [hz, e0, comp_zero] at e
  exact e.symm

include one in
theorem free_hom_scalar (g : L.obj (U.obj V) ⟶ V) :
    ∃ x : k, x • a.counit.app V = g := by
  have hs := (finrank_eq_one_iff_of_nonzero _ (id_ne_zero_of_line k one)).mp one
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp
    (show a.homEquiv _ _ g ∈ Submodule.span k {𝟙 (U.obj V)} from hs.symm ▸ Submodule.mem_top)
  refine ⟨x, (a.homEquiv _ _).injective ?_⟩
  rw [a.homEquiv_unit, U.map_smul, Linear.comp_smul, a.right_triangle_components, hx]
  rfl

namespace IsRelativeCover
include one a

theorem scalar (c : IsRelativeCover U p) (finite : HasFiniteLength P) (g : P ⟶ V) :
    ∃ x : k, x • p = g := by
  let : IsSplitEpi (U.map (a.counit.app V)) :=
    IsSplitEpi.mk' ⟨a.unit.app (U.obj V), a.right_triangle_components V⟩
  obtain ⟨r, hi, _⟩ := c.retract finite (Bar.projective_free a _) (a.counit.app V)
  obtain ⟨x, hx⟩ := free_hom_scalar a k one (r.r ≫ g)
  exact ⟨x, by rw [← hi, ← Linear.comp_smul, hx, r.retract_assoc]⟩

theorem finrank_hom (c : IsRelativeCover U p) (finite : HasFiniteLength P) :
    finrank k (P ⟶ V) = 1 := by
  have := c.split
  rw [finrank_eq_one_iff_of_nonzero p (split_ne_zero k one)]
  exact top_unique fun g _ => Submodule.mem_span_singleton.mpr (c.scalar a k one finite g)

end IsRelativeCover

end CatLib
