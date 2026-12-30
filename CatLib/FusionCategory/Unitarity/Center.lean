/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:52:23 +08:00
-/
module

public import CatLib.TensorCategory.Center.Semisimple.UnitaryModel
public import CatLib.FusionCategory.Unitarity.Linear.Comparison
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence
public import CatLib.FusionCategory.Sphericalization.PositivePivot

/-! # Hilbert presentations of Drinfeld centers

The positive pivot makes the dimensions of simple objects positive in the
chosen spherical structure. The unitary center theorem then supplies a proper
braided dagger. Correcting its signs and choosing operator norms gives a
Hilbert presentation in the original object and morphism universes.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter GradedHilbert

attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

/-- The simple dimensions of a Perron pivot are positive as endomorphisms
of the tensor unit. -/
theorem PivotalStructure.hasPositiveDimensions {C : Type*} [Category* C] [FusionCategory ℂ C]
    (p : PivotalStructure C)
    (h : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) :
    letI := p
    FusionCategory.HasPositiveDimensions C := by
  let := p
  intro X hx
  have e : pivotalDimension ℂ p X = (fusionFPDim ℂ X : ℂ) := by
    have W := h (SimpleClass.of X)
    unfold pivotalDimension at W ⊢
    rw [pivotalDimension_iso p (SimpleClass.repOfIso X),
      fusionFPDim_iso ℂ (SimpleClass.repOfIso X)] at W
    exact W
  refine ⟨fusionFPDim ℂ X, fusionFPDim_pos_of_nonzero ℂ X (Simple.not_isZero X), ?_⟩
  rw [← e]
  exact congrArg (fun f : End (𝟙_ C) => f.asHom)
    ((TensorCategory.unitEndEquiv (k := ℂ) (C := C)).apply_symm_apply (p.dim X)).symm

/-- A proper braided monoidal dagger yields a unitary fusion model after
sign correction and a compatible choice of norms. -/
theorem FusionCategory.IsUnitary.unitaryModel {P : Type*} [Category* P]
    [FusionCategory ℂ P] [BraidedCategory P]
    (h : FusionCategory.IsUnitary P) : Nonempty (UnitaryModel P) := by
  obtain ⟨U⟩ := h
  let := AdmitsFusion.ofExisting ℂ P
  obtain ⟨d, dl, m⟩ := TensorCategory.UnitaryStructure.exists_isUnitaryBraidedFusion U
  let := TensorCategory.IsUnitaryFusion.admitsCStarNorm P
  let c := AdmitsCStarNorm.toCStarCategory P
  let := UnitaryFusionCategory.ofExisting P
  exact ⟨UnitaryModel.ofUnitary P⟩

/-- The Drinfeld center of a unitary fusion category admits a Hilbert presentation. -/
theorem FusionCenter.unitaryModel_of_unitary (C : Type*) [Category* C] [UFC C] :
    Nonempty (UnitaryModel (Center C)) := by
  let := AdmitsFusion.ofExisting ℂ C
  let := TensorCategory.IsUnitaryFusion.ofExisting C
  let U : FusionCategory.MonoidalUnitaryStructure C :=
    { toDaggerCategory := inferInstance
      toDaggerLinear := inferInstance
      toIsProperDagger := inferInstance
      toUnitaryMonoidalCategory := inferInstance }
  have pos := FusionCategory.MonoidalUnitaryStructure.isPositiveDefinite_positiveCorrection
    (U := U)
  obtain ⟨p, ⟨hs, hp⟩, _⟩ := (CatLib.Unitary.pseudoUnitary C).existsUnique_positivePivot
  let := p
  have : TraceSpherical C := ⟨p.isTraceSpherical_of_isSpherical ℂ hs⟩
  obtain ⟨P, c, a, l, t, mp, ml, r, b, s, E, br, add, lin, hE, hmod, _, hu⟩ :=
    FusionCategory.Center.exists_unitaryModel pos (p.hasPositiveDimensions hp)
  have := hmod.toIsFusionCategory
  let := FusionCategory.ofExisting ℂ P
  have e : TensorCategory.IsTensorEquivalent ℂ (Center C) P :=
    (TensorCategory.isTensorEquivalent_iff ℂ _ _).mpr
      ⟨E.asEquivalence, inferInstanceAs E.Monoidal, add, lin⟩
  exact e.unitaryModel_iff.mpr hu.unitaryModel

end CatLib
