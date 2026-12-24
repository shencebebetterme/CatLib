/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:16:31 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import CatLib.CategoryTheory.Homological.Bar.RelativeLift

/-! # The allowable short exact sequences of a resolvent pair
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z N : C} {i : X ⟶ Y} {q : Y ⟶ Z}

/-- A short exact sequence whose projection splits after applying `U`. -/
structure AllowableExact (U : C ⥤ D) {X Y Z : C} (i : X ⟶ Y) (q : Y ⟶ Z) : Prop where
  zero : i ≫ q = 0
  exact : (ShortComplex.mk i q zero).ShortExact
  split : IsSplitEpi (U.map q)

namespace AllowableExact

variable (h : AllowableExact U i q)

include h in
theorem mono : Mono i := h.exact.mono_f

include h in
theorem epi : Epi q := h.exact.epi_g

include h in
theorem allowable : Allowable U q := by
  let := h.split
  exact ⟨section_ (U.map q), by rw [IsSplitEpi.id, comp_id]⟩

theorem of_allowable [U.PreservesEpimorphisms] {w : i ≫ q = 0}
    (e : (ShortComplex.mk i q w).ShortExact) (a : Allowable U q) :
    AllowableExact U i q := by
  let : Epi q := e.epi_g
  exact ⟨w, e, Augmented.split_of_epi a⟩

/-- Factor a morphism through the kernel term. -/
def lift {T : C} (f : T ⟶ Y) (w : f ≫ q = 0) : T ⟶ X :=
  letI := h.mono
  h.exact.exact.lift f w

@[reassoc (attr := simp)]
theorem lift_i {T : C} (f : T ⟶ Y) (w : f ≫ q = 0) : h.lift f w ≫ i = f := by
  let := h.mono
  exact h.exact.exact.lift_f f w

/-- Factor a morphism through the cokernel term. -/
def desc {T : C} (f : Y ⟶ T) (w : i ≫ f = 0) : Z ⟶ T :=
  letI := h.epi
  h.exact.exact.desc f w

@[reassoc (attr := simp)]
theorem q_desc {T : C} (f : Y ⟶ T) (w : i ≫ f = 0) : q ≫ h.desc f w = f := by
  let := h.epi
  exact h.exact.exact.g_desc f w

end AllowableExact

end CatLib
