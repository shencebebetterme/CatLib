/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:45:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.Decomposition
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericRestriction
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericSpecialization
public import CatLib.HopfAlgebra.Quantum.IntegralSimple

/-! # Restriction of simple graded highest-weight modules

The generic comparison map is surjective. Thus a nonzero vector of a
simple graded highest-weight module is cyclic for the ordinary algebra.
Its highest vector still has the specified weight, so the ordinary simple
quotient of the corresponding Verma module identifies the restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

open CategoryTheory ModuleRep
set_option backward.isDefEq.respectTransparency false

universe u

/-- Recognize an ordinary simple module from one highest vector in its
root-lattice presentation. -/
theorem FiniteTypeOne.iso_highestObject_of_vector
    {k I : Type u} [Field k] [Fintype I] {D : Datum k I}
    (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType) {X : FiniteTypeOne D}
    [IsSimpleModule (U D) (Action X.obj.ρ)] {a : I → ℤ} (ha : 0 ≤ a) {v : X.obj.V}
    (hv : IsHighestWeightVector D.rootLattice (Action (rootAction D X.obj.ρ))
      (D.weight a) (Action.of _ v)) :
    Nonempty (X ≅ FiniteTypeOne.highestObject hq hD ⟨a, ha⟩) := by
  have := (Action.isSimpleModule_pullback_iff (rootLatticeEquiv D).symm (Action X.obj.ρ)).mpr
    inferInstance
  have hsep := LatticeDatum.serreDatum_wt_ne_one (D.generic_powers hq)
    (LatticeDatum.separates_rootLattice D hD)
  obtain ⟨e⟩ : Nonempty (Action X.obj.ρ ≃ₗ[U D] highestSimple D a) :=
    (Action.nonempty_equiv_pullback_iff (rootLatticeEquiv D)
      (SimpleModule D.rootLattice (D.weight a)) (Action X.obj.ρ)).mpr
        (nonempty_equiv_simpleModule hsep hv)
  refine ⟨(ordinaryTypeOne D).isoMk (FiniteModuleRep.isoMk
    ((Action.of X.obj.ρ).trans (e.restrictScalars k)).toModuleIso ?_)⟩
  exact fun r x => map_smul e r (Action.of X.obj.ρ x)

namespace Lusztig
open WeightModule FiniteTypeOne

variable {k I : Type} [Field k] {D : Datum k I} {a : I → ℕ}
  {X : WeightModule D} {x : X.obj.V}

/-- Restriction preserves a graded highest vector even at a root of unity. -/
theorem GradedHighest.restrict_highest (hx : GradedHighest a X x) :
    IsHighestWeightVector D.rootLattice (Action (rootAction D ((restrict D).obj X).obj.ρ))
      (D.weight fun i => (a i : ℤ)) (Action.of _ x) := by
  refine ⟨hx.ne_zero, (mem_rootWeightSpace_restrict_iff X x _).mpr hx.weight, fun i => ?_⟩
  rw [LatticeDatum.raising, ← rootLatticeEquiv_apply, Action.smul_of, rootAction,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  change X.obj.ρ (fromOrdinary D (E D i)) x = 0
  rw [E, fromOrdinary_gen]
  exact hx.killed i 1 Nat.one_pos

variable (hq : ¬ IsOfFinOrder D.q)

include hq in
/-- At infinite order every nonzero vector is cyclic under the ordinary
generators, since they generate all the divided powers. -/
theorem GradedHighest.isSimpleModule_restrict [Simple X] (hx : GradedHighest a X x) :
    IsSimpleModule (U D) (Action ((restrict D).obj X).obj.ρ) := by
  have h := hx.hasIntegralWeights (fun i => D.generic_factorial_ne_zero hq i (a i))
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨⟨⟨x, 0, hx.ne_zero⟩⟩, ?_⟩
  intro v hv w
  obtain ⟨r, hr⟩ := h.cyclic v hv w
  obtain ⟨t, rfl⟩ := fromOrdinary_surjective D hq r
  exact ⟨t, hr⟩

variable [Fintype I] (hD : D.IsFiniteType)

/-- The ordinary highest weight of a simple graded module is its integral degree. -/
theorem GradedHighest.restrict_iso_highestObject [Simple X] (hx : GradedHighest a X x) :
    Nonempty ((restrict D).obj X ≅
      highestObject hq hD ⟨fun i => (a i : ℤ), fun i => Int.natCast_nonneg (a i)⟩) := by
  have := hx.isSimpleModule_restrict hq
  exact iso_highestObject_of_vector (X := (restrict D).obj X) hq hD
    (fun i => Int.natCast_nonneg (a i)) hx.restrict_highest

/-- The chosen simple realization of a dominant label restricts to the
ordinary highest-weight representative of the same label. -/
theorem Realizable.restrict_iso_highestObject [CharZero k] (h : Realizable D a) :
    Nonempty ((restrict D).obj h.simpleModule ≅
      highestObject hq hD ⟨fun i => (a i : ℤ), fun i => Int.natCast_nonneg (a i)⟩) :=
  (h.integralSimpleModule_highest (fun i => D.generic_factorial_ne_zero hq i (a i))).restrict_iso_highestObject
    hq hD

end Lusztig
end CatLib.QuantumGroup
