/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:56:43 +08:00
-/
import papers.P2008_Ostrik_FormalCodegrees.Main

/-! # Formal codegrees, the two global dimensions, and braided squared norms -/

open CatLib CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
set_option backward.isDefEq.respectTransparency false

section General
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [MultifusionCategory k C]
    {L V : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [AddCommGroup V] [Module L V] [Nontrivial V]
    (ρ : GrothendieckRing C →+* Module.End L V)

-- No assumed enumeration, dimension bound, diagonal support, or simple
-- tensor unit. Read the ideal condition directly on the Schur scalar.
example (irr : ∀ W : Submodule L V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) :
    letI := SimpleClass.fintype k C
    ∃ c : L, (∑ i : SimpleClass C, LinearMap.trace L V (ρ (of (fusionDualClass k i).rep)) •
        ρ (of i.rep)) = c • 1 ∧
      ∃ hc : IsIntegral ℤ c, ∀ σ : L ≃ₐ[ℚ] L,
        Ideal.span ({⟨c,hc⟩} : Set (integralClosure ℤ L)) =
        Ideal.span ({⟨σ c, hc.map σ.toRingEquiv.toRingHom.toIntAlgHom⟩} :
          Set (integralClosure ℤ L)) := by
  let := SimpleClass.fintype k C
  have h : ∀ W : Submodule L V, (∀ i : SimpleClass C, ∀ v ∈ W, ρ (of i.rep) v ∈ W) →
      W = ⊥ ∨ W = ⊤ := Codegree.irreducible_on_basis (multifusionBasis k C) ρ irr |>
    fun r => by simpa only [multifusionBasis_apply] using r
  exact ⟨_, MultifusionCategory.formalCodegree_action k ρ h,
    MultifusionCategory.formalCodegree_isDNumber k ρ h⟩
end General

section Complex
variable {C : Type*} [Category* C] [MultifusionCategory ℂ C] [Fintype (SimpleClass C)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V] [FiniteDimensional ℂ V]

example (ρ : GrothendieckRing C →+* Module.End ℂ V)
    (irr : InducedUnit.IsIrreducibleFusionRepresentation ρ) :
    IsDNumber (InducedUnit.representationCodegree ρ) :=
  InducedUnit.multifusionCodegree_isDNumber ρ irr
end Complex

section Dimensions
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]

example (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (σ : k ≃ₐ[ℚ] k) :
    IsIntegral ℤ (categoricalDimOfIso k s / σ (categoricalDimOfIso k s)) :=
  (categoricalDimOfIso_isDNumber k s).integral_ratio σ

example [BraidedCategory C] (X : C) [Simple X] (t : X ≅ (doubleDual C).obj X) :
    IsDNumberIn (squaredNormOfIso k t) :=
  braided_squaredNorm_isDNumber k X t
end Dimensions

example (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category.{0} C] [FusionCategory k C] :
    IsDNumber (fusionGlobalFPDim (C := C) k : ℂ) :=
  FusionCategory.globalFPDim_isDNumber k C

#print axioms CornerRepresentation.trace_compress
#print axioms CornerRepresentation.irreducible
#print axioms Codegree.formal_corner
#print axioms BlockMorita.diagonalLabels_dual
#print axioms BlockMorita.exists_nonzero_unit_summand
#print axioms BlockMorita.diagonalRepresentation
#print axioms BlockMorita.diagonalRepresentation_irreducible
#print axioms BlockMorita.diagonalRepresentation_codegree
#print axioms InducedUnit.multifusionCodegree_isDNumber
#print axioms IsDNumberIn
#print axioms IsDNumber.map_algebraicNumbers
#print axioms ActionSpan.irreducible_map
#print axioms Codegree.formalOver_isDNumberIn
#print axioms Codegree.schur_action_over
#print axioms MultifusionCategory.complexCodegree_isDNumber
#print axioms MultifusionCategory.formalCodegree
#print axioms MultifusionCategory.formalCodegree_action
#print axioms MultifusionCategory.formalCodegree_isDNumber
#print axioms InducedUnit.representationCodegree_isDNumber
#print axioms InducedUnit.representationCodegree_conditions
#print axioms IntrinsicSphericalization.intrinsicDimension_isDNumber
#print axioms FusionCategory.perron_codegree
#print axioms FusionCategory.globalFPDim_isDNumber
#print axioms ModularDatum.integral_dimension_ratios
#print axioms ModularDatum.normalization_isDNumber
#print axioms FusionCenter.spherical_dimension_isDNumber
#print axioms FusionCenter.CanonicalCover.categoricalDimension_twice
#print axioms FusionCenter.categoricalDimOfIso_isDNumber
#print axioms ModularDatum.dimension_isDNumber
#print axioms FusionCenter.modular_simple_dimension_isDNumber
#print axioms FusionCenter.central_simple_dimension_isDNumber
#print axioms FusionCenter.CanonicalCover.exists_simple_dimension
#print axioms FusionCenter.CanonicalCover.braiding
#print axioms FusionCenter.braided_squaredNorm_isDNumber
