/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:39:19 +08:00
-/
module

public import CatLib.Classification.LowRankGalois
public import CatLib.Classification.LowRankUnitary
public import CatLib.Classification.UnitaryFusionModels

/-!
# Unitary models, scalar conjugates and intrinsic dimension

For categories of rank at most five the intrinsic dimension detects
unitarizability. A scalar twist admits a unitary model precisely when
the automorphism carries that dimension to the Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
universe u v

namespace LowRankRules
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]

/-- This criterion requires no choice of pivotal or spherical structure. -/
theorem unitaryModel_iff_globalDim (r : Nat.card (SimpleClass C) ≤ 5) :
    Nonempty (UnitaryModel C) ↔ globalDim ℂ C = (fusionGlobalFPDim (C := C) ℂ : ℂ) :=
  (unitaryModel_iff (C := C) r).trans (isPseudoUnitary_iff_globalDim C)

/-- A fixed Galois element, with no continuity assumption on the automorphism. -/
theorem unitaryModel_conjugate_iff_globalDim (r : Nat.card (SimpleClass C) ≤ 5)
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
     Nonempty (UnitaryModel C)) ↔ σ (globalDim ℂ C) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  have p := pseudoUnitary_conjugate_iff_globalDim (C := C) σ
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  exact (unitaryModel_iff (C := C) r).trans p

/-- For a unitarizable category the Galois elements preserving
unitarizability are exactly the stabilizer of the intrinsic dimension. -/
theorem unitaryModel_conjugate_iff_fixed (r : Nat.card (SimpleClass C) ≤ 5)
    (h : Nonempty (UnitaryModel C)) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
     Nonempty (UnitaryModel C)) ↔ σ (globalDim ℂ C) = globalDim ℂ C := by
  rw [unitaryModel_conjugate_iff_globalDim r σ, (unitaryModel_iff_globalDim r).mp h]

theorem hasUnitaryConjugate_iff (r : Nat.card (SimpleClass C) ≤ 5) :
    HasUnitaryConjugate C ↔ HasPseudoUnitaryConjugate C :=
  (exists_congr fun σ => unitaryModel_conjugate_iff_globalDim (C := C) r σ).trans
    CatLib.hasPseudoUnitaryConjugate_iff.symm

/-- The existence question for the whole orbit can be decided from the
two integral minimal polynomials, without choosing an automorphism. -/
theorem hasUnitaryConjugate_iff_minpoly (r : Nat.card (SimpleClass C) ≤ 5) :
    HasUnitaryConjugate C ↔
      minpoly ℤ (globalDim ℂ C) = minpoly ℤ (fusionGlobalFPDim (C := C) ℂ : ℂ) :=
  (hasUnitaryConjugate_iff r).trans CatLib.hasPseudoUnitaryConjugate_iff_minpoly

/-- One polynomial comparison tests whether a *common* scalar conjugate
admits unitary models for an entire finite family in this rank range. -/
theorem simultaneous_unitaryModel_iff_minpoly {ι : Type*} [Fintype ι]
    (P : ι → FusionModel.{u,v,0} ℂ) (r : ∀ i, Nat.card (SimpleClass (P i).carrier) ≤ 5) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i, Nonempty (UnitaryModel ((P i).conjugate σ.toRingEquiv).carrier)) ↔
      minpoly ℤ (∑ i, globalDim ℂ (P i).carrier) =
        minpoly ℤ (∑ i, (fusionGlobalFPDim (C := (P i).carrier) ℂ : ℂ)) := by
  refine Iff.trans ?_ (FusionModel.simultaneous_pseudoUnitary_iff_minpoly P)
  apply exists_congr
  intro σ
  exact forall_congr' fun i =>
    unitaryModel_iff (C := ((P i).conjugate σ.toRingEquiv).carrier) (r i)

/-- Numerical obstruction to the existence of any unitarizable scalar conjugate. -/
theorem no_unitary_conjugate_iff_rank_and_dimension (r : Nat.card (SimpleClass C) ≤ 5) :
    ¬ HasUnitaryConjugate C ↔ Nat.card (SimpleClass C) = 4 ∧ globalDim ℂ C = 5 :=
  (not_congr (hasUnitaryConjugate_iff r)).trans
    (no_pseudoUnitary_conjugate_iff_rank_and_dimension r)

/-- For every tensor-invariant family in this range, forgetting the unitary
structure identifies actual unitary classes with pseudo-unitary classes. -/
def unitaryTensorClasses (W : FusionModel.{u,v,0} ℂ → Prop)
    (closed : ∀ {P Q : FusionModel.{u,v,0} ℂ},
      IsTensorEquivalent ℂ P.carrier Q.carrier → W P → W Q)
    (bounded : ∀ M, W M → Nat.card (SimpleClass M.carrier) ≤ 5) :
    Quotient (UnitaryFusionModel.tensorRelation W) ≃
      Quotient (FusionModel.tensorRelation (fun P => W P ∧ IsPseudoUnitary P.carrier)) :=
  UnitaryFusionModel.perronEquiv W closed fun M w => (unitaryModel_iff (bounded M w)).mpr

end LowRankRules
end CatLib
