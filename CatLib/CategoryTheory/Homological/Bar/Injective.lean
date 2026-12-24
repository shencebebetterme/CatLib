/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:38:47 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Cocycle
public import CatLib.CategoryTheory.Homological.Bar.RelativeLift
public import CatLib.CategoryTheory.Homological.TensorCobar

/-! # Vanishing with a relatively injective target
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

theorem split_fromOpcycles (S : ShortComplex C) (h : S.Exact) (a : Allowable U S.g) :
    IsSplitMono (U.map S.fromOpcycles) := by
  obtain ⟨s, hs⟩ := a
  let := h.mono_fromOpcycles
  refine IsSplitMono.mk' ⟨s ≫ U.map S.pOpcycles, ?_⟩
  apply (cancel_epi (U.map S.pOpcycles)).mp
  apply (cancel_mono (U.map S.fromOpcycles)).mp
  rw [comp_id, assoc, assoc, assoc, ← U.map_comp, S.p_fromOpcycles,
    ← assoc (U.map S.pOpcycles), ← U.map_comp, S.p_fromOpcycles, hs]

namespace Resolves

variable (hP : P.Resolves U) {Y : C} (hY : IsInjectiveRelativeTo U Y)
include hP hY

theorem primitive (n : ℕ) (f : P.obj (n+2) ⟶ Y) (hf : P.d (n+2) ≫ f = 0) :
    ∃ b, P.d (n+1) ≫ b = f := by
  let S := ShortComplex.mk _ _ (P.square (n+1))
  let := split_fromOpcycles S (hP.exact (n+1)) (hP.allowable (n+1))
  obtain ⟨b, hb⟩ := hY S.fromOpcycles (S.descOpcycles f hf)
  exact ⟨b, by rw [← show S.pOpcycles ≫ S.fromOpcycles = P.d (n+1) from S.p_fromOpcycles,
    assoc, hb, S.p_descOpcycles]⟩

/-- Relative Ext into a relatively injective object vanishes in positive degrees. -/
theorem isZero_of_injective (k : Type*) [CommRing k] [Linear k C] {n : ℕ} (hn : 0 < n) :
    IsZero ((P.complex k Y).homology n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let h : Subsingleton ((P.complex k Y).homology (n+1)) := by
    apply subsingleton_of_forall_eq (0 : (P.complex k Y).homology (n+1))
    intro x
    obtain ⟨f, rfl⟩ := P.classOf_surjective k _ _ x
    rw [P.classOf_eq_zero, P.boundary_succ]
    exact hP.primitive hY n f.val f.property
  exact ModuleCat.isZero_of_subsingleton _

end Resolves

end CatLib.Augmented
