/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:00:45 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.Vacuum
public import CatLib.TensorCategory.Condensation.EtaleTower
public import CatLib.TensorCategory.Module.SeparableReflection

/-! # Testing separability under the right adjoint on the tensor unit

Over any field, the right adjoint of a dominant braided tensor functor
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
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)

local notation "A₀" => R.mapMon.obj (Mon.trivial D)
include a dom

/-- Reflection does not require the base algebra to be separable. -/
theorem separable_of_rightAdjoint (B : Mon D)
    (h : IsSeparableAlgebraObject (R.mapMon.obj B).X) :
    IsSeparableAlgebraObject B.X := by
  let : IsCommMonObj (A₀).X := rightAdjoint_comm a (CommMon.trivial D).X
  let E := dom.vacuumEquivalence (k := k) a
  let T := E.equiv.functor.mapMon.obj B
  let := dom.vacuumForgetIso_monoidal (k := k) a
  let g := (Functor.mapMonNatIso (dom.vacuumForgetIso (k := k) a) ≪≫
    Functor.mapMonCompIso).app B
  have s := LocalModules.separable_of_ambientAlgebra (A₀).X T
    (IsSeparableAlgebraObject.of_monIso g h)
  exact IsSeparableAlgebraObject.of_map E.equiv.functor E.equiv.fullyFaithfulFunctor (A := B.X) s

theorem rightAdjoint_separable_iff (base : IsSeparableAlgebraObject (A₀).X)
    (B : Mon D) :
    IsSeparableAlgebraObject (R.mapMon.obj B).X ↔ IsSeparableAlgebraObject B.X := by
  refine ⟨dom.separable_of_rightAdjoint (k := k) a B, fun h => ?_⟩
  let : IsCommMonObj (A₀).X := rightAdjoint_comm a (CommMon.trivial D).X
  let E := dom.vacuumEquivalence (k := k) a
  let T := E.equiv.functor.mapMon.obj B
  let := dom.vacuumForgetIso_monoidal (k := k) a
  let g := (Functor.mapMonNatIso (dom.vacuumForgetIso (k := k) a) ≪≫
    Functor.mapMonCompIso).app B
  have s := (LocalModules.ambientAlgebra_separable_iff (A₀).X base T).mpr
    (IsSeparableAlgebraObject.map E.equiv.functor B.X h)
  exact IsSeparableAlgebraObject.of_monIso g.symm s

/-- To test preservation for all associative algebras, it suffices
to test the tensor unit. -/
theorem rightAdjoint_preserves_separability_iff :
    (∀ B : Mon D, IsSeparableAlgebraObject B.X →
      IsSeparableAlgebraObject (R.mapMon.obj B).X) ↔
    IsSeparableAlgebraObject (A₀).X :=
  ⟨fun h => h (Mon.trivial D) isSeparable_tensorUnit,
    fun h B => (dom.rightAdjoint_separable_iff (k := k) a h B).mpr⟩

variable [F.Linear k]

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
