/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:49:51 +08:00
-/
module

public import CatLib.Modular.FixedMultiplicity
public import CatLib.Modular.JointChannels
import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
import CatLib.FusionRing.Reindex

/-! # Joint realization of raw matrices by numerical equations

The entries need not be packaged with an integral row basis. In any
characteristic we can quantify over integer multiplicities and duality
on the given finite label set. For each such choice the remaining
unknowns form one finite system of polynomial equations. This does not
bound the multiplicities to search for.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionMultiplicity
universe z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I k : Type z} [Field k] [Fintype I] [DecidableEq I]

/-- A purely numerical condition. The slot type is finite for every choice
of the common bound. The same labelling is used for both matrices. -/
def JointIdealTest (u : I) (S : Matrix I I k) (T : I → k) : Prop :=
  IsUnit S ∧ ∃ nz : ∀ i, T i ≠ 0,
    let θ := fun i => (Units.mk0 (T i) (nz i))⁻¹
    ∃ (n : ℕ) (N : Rules I (Fin n)) (dual : I → I) (inv : Function.Involutive dual)
      (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot)),
      N.unit = u ∧ (∀ i, θ (dual i) = θ i) ∧ N.Balances S θ ∧
        N.modularIdeal dual inv vac θ (S N.unit) ≠ ⊤

variable [IsAlgClosed k]

/-- This criterion for raw entries does not assume characteristic zero,
a based ring, a category, or a bound on the multiplicities. -/
theorem jointRealizable_iff_proper (u : I) (S : Matrix I I k) (T : I → k) :
    JointRealizable u S T ↔ JointIdealTest u S T := by
  classical
  rw [jointRealizable_iff_channels]
  constructor
  · rintro ⟨hs,nz,C,c,b,e,h⟩
    let := Fintype.ofEquiv I e
    let A := fusionBasedRingData (C := C) k
    let R := A.reindex e
    let Q : CatLib.Categorification R k C :=
      { ringEquiv := (fusionCategorification (C := C) k).ringEquiv
        indices := e
        on_basis i := by
          rw [show R.basis i = A.basis (e i) from A.reindex_basis e i]
          exact (fusionCategorification (C := C) k).on_basis (e i) }
    have hu : Q.rules.unit = u := e.injective
      ((Q.rules.unit_eq_of_multiplicities k e Q.multiplicity_card).trans h.unit.symm)
    refine ⟨hs,nz,_,Q.rules,R.dual,R.dual_involutive,R.unique_vacuum ⟨_,Q.basis_unitClass⟩,hu,?_⟩
    apply (Q.rules.realizesMatrices_iff_proper S (fun i => (Units.mk0 (T i) (nz i))⁻¹)
      R.dual R.dual_involutive (R.unique_vacuum ⟨_,Q.basis_unitClass⟩)).mp
    exact ⟨C,c,b,e,h.ribbon,Q.multiplicity_card,(congrArg e hu).trans h.unit,h.entries,h.twist⟩
  · rintro ⟨hs,nz,n,N,dual,inv,vac,hu,ok⟩
    obtain ⟨C,c,b,e,r,_,he,a,t⟩ := (N.realizesMatrices_iff_proper S
      (fun i => (Units.mk0 (T i) (nz i))⁻¹) dual inv vac).mpr ok
    rw [hu] at he
    exact ⟨hs,nz,C,c,b,e,RibbonMatrixConditions.of_entries r he a t⟩

/-- Test labels in an arbitrary universe using any finite numbering
in the field universe. -/
theorem jointRealizable_iff_proper_reindex {J : Type*}
    (u : J) (S : Matrix J J k) (T : J → k) (e : I ≃ J) :
    JointRealizable u S T ↔ JointIdealTest (e.symm u) (S.submatrix e e) (T ∘ e) :=
  (JointRealizable.reindex_iff e).symm.trans (jointRealizable_iff_proper _ _ _)

end CatLib.ModularDatum
