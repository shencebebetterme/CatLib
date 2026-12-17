/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:09:22 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Hierarchy

/-! # Cyclicity and duality of the chosen spherical trace

These identities implement the spherical trace formulas of TauCeti's
`Monoidal.Pivotal.Spherical` (f98bd9c3) with CatLib's choices of duals and pivot.
-/

@[expose] public section
open CategoryTheory MonoidalCategory
namespace CatLib

variable {C : Type*} [Category* C]

section
variable [MonoidalCategory C] [RightRigidCategory C]

/-- Sphericity of an explicit pivot is exactly invariance under taking the dual of
every endomorphism. -/
theorem PivotalStructure.isTraceSpherical_iff_trace_mate (p : PivotalStructure C) :
    p.IsTraceSpherical ↔ ∀ (X : C) (f : X ⟶ X), p.leftTrace (rightAdjointMate f) = p.leftTrace f := by
  constructor
  · intro h X f
    exact (p.rightTrace_eq_leftTrace_mate f).symm.trans (h f).symm
  · intro h X f
    exact (h X f).symm.trans (p.rightTrace_eq_leftTrace_mate f).symm

end

namespace SphericalCategory
variable [SphericalCategory C] {X Y : C}

theorem trace_cyclic (f : X ⟶ Y) (g : Y ⟶ X) : trace (f ≫ g) = trace (g ≫ f) :=
  pivotalEndTrace_cyclic _ f g

theorem trace_conjugate (e : X ≅ Y) (f : X ⟶ X) :
    trace (e.inv ≫ f ≫ e.hom) = trace f := by
  rw [trace_cyclic, Category.assoc, e.hom_inv_id, Category.comp_id]

@[simp] theorem trace_mate (f : X ⟶ X) : trace (rightAdjointMate f) = trace f :=
  (PivotalCategory.pivotal.isTraceSpherical_iff_trace_mate.mp traceSpherical) X f

end SphericalCategory
end CatLib
