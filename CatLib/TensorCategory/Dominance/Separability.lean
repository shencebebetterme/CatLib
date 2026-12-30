/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:00:45 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.Vacuum
public import CatLib.TensorCategory.Condensation.AdjointSeparability

/-! # Testing separability under the right adjoint on the tensor unit

Over any field, the right adjoint of a dominant tensor functor
with finite multitensor target reflects separability of associative algebras.
It preserves separability of all of them exactly when its value on
the unit is a separable algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant

open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D]
    {F : C ⥤ D} {R : D ⥤ C} [R.LaxMonoidal]

local notation "A₀" => R.mapMon.obj (Mon.trivial D)

section
variable [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
include a dom

/-- Reflection does not require the base algebra to be separable. -/
theorem separable_of_rightAdjoint (B : Mon D)
    (h : IsSeparableAlgebraObject (R.mapMon.obj B).X) :
    IsSeparableAlgebraObject B.X := by
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact TensorFunctor.separable_of_rightAdjoint a B h

theorem rightAdjoint_separable_iff (base : IsSeparableAlgebraObject (A₀).X)
    (B : Mon D) :
    IsSeparableAlgebraObject (R.mapMon.obj B).X ↔ IsSeparableAlgebraObject B.X := by
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact TensorFunctor.rightAdjoint_separable_iff a base B

/-- Preservation for all associative algebras can be tested on the tensor unit. -/
theorem rightAdjoint_preserves_separability_iff :
    (∀ B : Mon D, IsSeparableAlgebraObject B.X →
      IsSeparableAlgebraObject (R.mapMon.obj B).X) ↔
    IsSeparableAlgebraObject (A₀).X := by
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact TensorFunctor.rightAdjoint_preserves_separability_iff a

end

variable [BraidedCategory C] [BraidedCategory D] [F.Braided] (a : F ⊣ R)
    [a.IsMonoidal] (dom : IsDominant F) [F.Linear k]

include a dom

/-- Connectedness is also reflected when the dominant functor is linear. -/
theorem connectedEtale_of_rightAdjoint (B : CommMon D)
    (h : IsConnectedEtaleAlgebraObject k (R.mapMon.obj B.toMon).X) :
    IsConnectedEtaleAlgebraObject k B.X := by
  let := (adjunction_additive a).1
  exact ⟨⟨B.comm, dom.separable_of_rightAdjoint (k := k) a B.toMon h.1.2⟩,
    (LinearAdjunction.unitHomEquiv k a B.X).finrank_eq.symm.trans h.2⟩

theorem connectedEtale_rightAdjoint_iff_of_separable (base : IsSeparableAlgebraObject (A₀).X)
    (B : CommMon D) :
    IsConnectedEtaleAlgebraObject k (R.mapMon.obj B.toMon).X ↔
      IsConnectedEtaleAlgebraObject k B.X := by
  refine ⟨dom.connectedEtale_of_rightAdjoint a B, fun h => ?_⟩
  let := (adjunction_additive a).1
  exact ⟨⟨rightAdjoint_comm a B.X, (dom.rightAdjoint_separable_iff (k := k) a base B.toMon).mpr h.1.2⟩,
    (LinearAdjunction.unitHomEquiv k a B.X).finrank_eq.trans h.2⟩

end CatLib.IsDominant
