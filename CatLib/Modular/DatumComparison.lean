/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:51:32 +08:00
-/
module

public import CatLib.Modular.DatumMarkingAction
public import CatLib.Modular.RibbonAction

/-! # Matching two categorifications of the same abstract datum

The two integral markings identify the matrix comparisons with the
symmetries of the abstract datum. An actual lift preserves the integral
coefficients in every characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum.Categorification
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] [IsAlgClosed k] [Fintype I] [DecidableEq I]
    {D : ModularDatum k I} {C A : Type*} [Category* C] [Category* A]
    [BraidedFusionCategory k C] [BraidedFusionCategory k A]
    (Q : D.Categorification C) (R : D.Categorification A)

/-- Match the two marked data by a prescribed symmetry of the original labels. -/
def compareBy (σ : D.symmetries) : ModularDataEquiv k Q.ribbon R.ribbon where
  labels := (Q.indices.symm.trans σ.val).trans R.indices
  unit := by
    rw [Equiv.trans_apply, Equiv.trans_apply, ← ModularDimension.vacuum_label Q,
      Equiv.symm_apply_apply, σ.property.1, ModularDimension.vacuum_label R]
  entry a b := by
    obtain ⟨i,rfl⟩ := Q.indices.surjective a
    obtain ⟨j,rfl⟩ := Q.indices.surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Q.sMatrix_eq, R.sMatrix_eq,
      σ.property.2.1]
  twist a := by
    obtain ⟨i,rfl⟩ := Q.indices.surjective a
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Q.twistScalar_eq,
      R.twistScalar_eq, σ.property.2.2]

@[simp] theorem compareBy_labels (σ : D.symmetries) (i : I) :
    (Q.compareBy R σ).labels (Q.indices i) = R.indices (σ.val i) := by
  simp [compareBy]

/-- Every matrix comparison is obtained from exactly one symmetry. -/
def comparisonEquiv : D.symmetries ≃ ModularDataEquiv k Q.ribbon R.ribbon :=
  Equiv.ofBijective (Q.compareBy R) (by
    constructor
    · intro σ δ h
      refine Subtype.ext (Equiv.ext fun i => R.indices.injective ?_)
      rw [← Q.compareBy_labels R, h, Q.compareBy_labels]
    · intro e
      let p := (Q.indices.trans e.labels).trans R.indices.symm
      have hp (i : I) : R.indices (p i) = e.labels (Q.indices i) := R.indices.apply_symm_apply _
      have mem : p ∈ D.symmetries := by
        refine ⟨R.indices.injective ?_, fun i j => ?_, fun i => ?_⟩
        · rw [hp, ModularDimension.vacuum_label Q, ModularDimension.vacuum_label R, e.unit]
        · rw [← R.sMatrix_eq, hp, hp, ← e.entry, Q.sMatrix_eq]
        · apply inv_injective
          apply Units.ext
          rw [← R.twistScalar_eq, hp, ← e.twist, Q.twistScalar_eq]
      refine ⟨⟨p,mem⟩, ModularDataEquiv.ext (Equiv.ext fun a => ?_)⟩
      obtain ⟨i,rfl⟩ := Q.indices.surjective a
      rw [Q.compareBy_labels]
      exact hp i)

/-- On one categorification the comparison is a group isomorphism. -/
def symmetryEquiv : D.symmetries ≃* ModularDataEquiv k Q.ribbon Q.ribbon where
  toEquiv := Q.comparisonEquiv Q
  map_mul' σ δ := by
    apply ModularDataEquiv.ext
    ext a
    obtain ⟨i, rfl⟩ := Q.indices.surjective a
    change (Q.compareBy Q (σ * δ)).labels (Q.indices i) =
      (Q.compareBy Q σ).labels ((Q.compareBy Q δ).labels (Q.indices i))
    rw [Q.compareBy_labels, Q.compareBy_labels, Q.compareBy_labels]
    rfl

/-- For a matrix symmetry, a braided comparison of the prescribed labels
already respects the ribbons. -/
theorem compareBy_lifts_iff (σ : D.symmetries) :
    (Q.compareBy R σ).Lifts ↔ ∃ E : LinearBraidedEquivalence k C A,
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.indices i) = R.indices (σ.val i) := by
  constructor
  · rintro ⟨E, _, h⟩
    exact ⟨E, fun i => by rw [h, Q.compareBy_labels]⟩
  · rintro ⟨E, h⟩
    apply (Q.compareBy R σ).lifts_of_braided E
    ext a
    obtain ⟨i, rfl⟩ := Q.indices.surjective a
    rw [h, Q.compareBy_labels]

/-- Even in positive characteristic an actual lift has to preserve the
integer multiplicities. -/
theorem integral_of_lifts {σ : D.symmetries} (h : (Q.compareBy R σ).Lifts) :
    σ ∈ D.integralSymmetries := by
  obtain ⟨E, a⟩ := (Q.compareBy_lifts_iff R σ).mp h
  intro i j l
  rw [ModularDimension.coeff_eq_multiplicity R, ModularDimension.coeff_eq_multiplicity Q,
    ← a i, ← a j, ← a l]
  exact congrArg (Nat.cast : ℕ → ℤ)
    ((FusionRulesEquiv.ofEquivalence k E.equiv).multiplicity _ _ _).symm

end CatLib.ModularDatum.Categorification
