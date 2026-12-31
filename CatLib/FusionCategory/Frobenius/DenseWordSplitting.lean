/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:00:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordAlgebra
public import CatLib.RepresentationTheory.Chevalley

/-! # Semisimplicity on the discrete generating pair -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


/-- The span of the dense subgroup already contains every image operator.
Continuity is imposed only at the chosen finite place. -/
theorem discrete_split {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ FreePair V} (h : PlaceContinuous κ.toRingHom ρ)
    (ss : ρ.IsSemisimpleRepresentation) :
    Representation.IsSemisimpleRepresentation (ρ.comp (incl _)) := by
  refine (RepresentationTheory.semisimple_iff_of_span_eq ρ (ρ.comp (incl _)) ?_).mp ss
  let D := Submodule.span ℂ (range (ρ.comp (incl _)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero D).mp
    refine (h.map D.mkQ).dense_ext (.const 0) (incl_dense _) ?_ g
    intro x
    exact (Submodule.Quotient.mk_eq_zero D).mpr (Submodule.subset_span (mem_range_self x))
  apply Submodule.span_mono
  rintro _ ⟨g,rfl⟩
  exact mem_range_self (incl _ g)

end CatLib.Frobenius.Growth
