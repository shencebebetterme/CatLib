/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:02:01 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryExistence
public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryTransport
public import CatLib.FusionCategory.Unitarity.Embedding

/-! # Unitarizability and minimal extensions

The chosen marking of the symmetric center transports to a Hilbert model.
It follows that every minimal extension is unitarizable exactly when its
base is unitarizable. This also determines which Witt classes occur over
a fixed unitarizable base.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

namespace Fermionic
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ}

/-- The existence of a Hilbert model for a minimal extension is equivalent
to that of a Hilbert model for the underlying slightly degenerate category. -/
theorem Extends.unitaryModel_iff (h : Extends B X) :
    Nonempty (UnitaryModel X.C) ↔ Nonempty (UnitaryModel B.C) := by
  constructor
  · obtain ⟨i,_⟩ := h
    exact UnitaryModel.of_embedding i.F i.ff
  · rintro ⟨V⟩
    let := V.braidedFusion
    let D : SuperWitt.Model ℂ :=
      { C := V.Category, base := B.base.postcomposeEquivalence V.braidedComparison.symm }
    let : CStarCategory D.C := inferInstanceAs (CStarCategory V.Category)
    let : UnitaryMonoidalCategory D.C := inferInstanceAs (UnitaryMonoidalCategory V.Category)
    exact (h.precomp (D := D) V.braidedComparison).unitaryModel

end Fermionic

namespace SuperWitt

/-- A unitarizable slightly degenerate category has exactly the usual
algebraic minimal-extension spectrum when one requires Hilbert presentations
of the total categories. -/
theorem baseChange_eq_classOf_iff_unitarizable (B : Model ℂ)
    (h : Nonempty (UnitaryModel B.C)) (x : WittGroup ℂ) :
    baseChange ℂ x = classOf B ↔
      ∃ X, Fermionic.Extends B X ∧ Nonempty (UnitaryModel X.C) ∧ Witt.classOf X = x := by
  rw [baseChange_eq_classOf_iff]
  constructor
  · rintro ⟨X,e,t⟩
    exact ⟨X,e,e.unitaryModel_iff.mpr h,t⟩
  · rintro ⟨X,e,_,t⟩
    exact ⟨X,e,t⟩

end SuperWitt
end CatLib
