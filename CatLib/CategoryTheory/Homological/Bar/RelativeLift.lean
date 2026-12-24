/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:23:21 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Lifting

/-! # Relative projectivity and lifting to the preceding term

The induced map onto cycles of an allowable exact sequence becomes
a split epimorphism after applying the functor. Preservation of
monomorphisms and epimorphisms suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

omit [Abelian C] [U.PreservesMonomorphisms] in
theorem split_of_epi {X Y : C} {f : X ⟶ Y} [Epi f] (h : Allowable U f) :
    IsSplitEpi (U.map f) := by
  obtain ⟨s, hs⟩ := h
  exact IsSplitEpi.mk' ⟨s, (cancel_epi (U.map f)).mp (hs.trans (comp_id _).symm)⟩

theorem split_toCycles (S : ShortComplex C) (h : S.Exact) (a : Allowable U S.f) :
    IsSplitEpi (U.map S.toCycles) := by
  obtain ⟨s, hs⟩ := a
  let := h.epi_toCycles
  refine IsSplitEpi.mk' ⟨U.map S.iCycles ≫ s, ?_⟩
  apply (cancel_epi (U.map S.toCycles)).mp
  apply (cancel_mono (U.map S.iCycles)).mp
  rw [comp_id, assoc, assoc, assoc, ← U.map_comp, S.toCycles_i,
    ← assoc (U.map S.toCycles), ← U.map_comp, S.toCycles_i, hs]

namespace Resolves

variable (h : Q.Resolves U) {X : C} (proj : IsProjectiveRelativeTo U X)
include h proj

omit [U.PreservesMonomorphisms] in
theorem first (b : X ⟶ Q.obj 0) : ∃ a, a ≫ Q.d 0 = b := by
  let := h.epi
  let := split_of_epi (h.allowable 0)
  exact proj (Q.d 0) b

theorem next (n : ℕ) (b : X ⟶ Q.obj (n+1)) (hb : b ≫ Q.d n = 0) :
    ∃ a, a ≫ Q.d (n+1) = b := by
  let S := ShortComplex.mk _ _ (Q.square n)
  let := split_toCycles S (h.exact n) (h.allowable (n+1))
  obtain ⟨a, ha⟩ := proj S.toCycles (S.liftCycles b hb)
  exact ⟨a, by rw [← show S.toCycles ≫ S.iCycles = Q.d (n+1) from S.toCycles_i,
    ← assoc, ha, S.liftCycles_i]⟩
end Resolves

end CatLib.Augmented
