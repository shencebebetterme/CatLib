/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:41:53 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum

/-! # The common field of ordinary and signed character codegrees

The field of the lifted simple dimensions contains the full sets of conjugates
of all ordinary and signed one-dimensional character codegrees and of the
intrinsic global dimension. Its degree bound therefore applies to their
compositum, including when duality permutes simple labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector IntermediateField BalancedCover
open scoped IntermediateField Classical
attribute [local instance] monoidal abelian coverRigid forgetMonoidal coverMonoidalPreadditive coverFusion coverFusionCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- All dimensions of objects in the sphericalization belong to the signed
dimension field, by decomposition into simple positive and negative lifts. -/
theorem coverDimension_mem_dimensionField (Y : Cover C) :
    pivotalDimension ℂ (coverPivotal C) Y ∈ dimensionField C := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let K := dimensionField C
  have dim (i : SimpleClass (Cover C)) : pivotalDimension ℂ (coverPivotal C) i.rep ∈ K :=
    signedDimension_mem C K.toSubfield (fun j => subset_adjoin ℚ (Set.range (simpleDimension C)) ⟨j,rfl⟩) i
  rw [pivotalDimension_sum_simples ℂ (coverPivotal C) Y]
  exact K.sum_mem fun j _ => K.mul_mem (K.natCast_mem _) (dim j)

/-- Central induction realizes E/σ(E) as the dimension of an object of
the cover, giving all conjugates σ(E) in the same signed dimension field. -/
theorem intrinsicConjugate_mem_dimensionField (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (categoricalDimOfIso ℂ s) ∈ dimensionField C := by
  let E := categoricalDimOfIso ℂ s
  have ne : E ≠ 0 := categoricalDimOfIso_ne_zero ℂ s
  have mem : E ∈ dimensionField C := intrinsicField_le s (mem_adjoin_simple_self ℚ E)
  obtain ⟨Y,eq⟩ := intrinsicDimension_galois_quotient_dimension s σ
  have quot : E / σ E ∈ dimensionField C := eq ▸ coverDimension_mem_dimensionField Y
  simpa [ne] using (dimensionField C).div_mem mem quot

/-- A formal codegree upstairs divided by two is already in the signed
dimension field downstairs. -/
theorem halfCodegree_mem_dimensionField [Fintype (SimpleClass (Cover C))] (ρ : GrothendieckRing (Cover C) →+* ℂ) :
    dualCodegree ρ / 2 ∈ dimensionField C := by
  let s := simpleDoubleDualIso (C := C) ℂ
  let E := categoricalDimOfIso ℂ s
  let K := dimensionField C
  have ne : E ≠ 0 := categoricalDimOfIso_ne_zero ℂ s
  have em : E ∈ K := intrinsicField_le s (mem_adjoin_simple_self ℚ E)
  by_cases h : dualCodegree ρ=0
  · simp [h]
  obtain ⟨Y,eq⟩ := dual_quotient_is_dimension (coverPivotal C) (coverPivotal_spherical C) ρ h
  rw [globalPivotalDimension_twice C (coverPivotal C) (coverPivotal_dimension C) s] at eq
  have quot : (2*E) / dualCodegree ρ ∈ K := eq ▸ coverDimension_mem_dimensionField Y
  have dm := K.div_mem em quot
  convert dm using 1
  field_simp [ne,h]

/-- Rational Galois automorphisms permute the ordinary character rows. -/
theorem ordinaryCodegree_conjugate_mem_dimensionField (χ : GrothendieckRing C →+* ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ (dualCodegree χ) ∈ dimensionField C := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  obtain ⟨ρ,h⟩ := ordinaryCodegree_lift (σ.toRingHom.comp χ)
  have inK := halfCodegree_mem_dimensionField ρ
  rw [h,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ)≠0)] at inK
  change (∑ i : SimpleClass C, σ (χ (GrothendieckRing.of i.rep)) * σ (χ (GrothendieckRing.of (i.repᘁ : C)))) ∈ _ at inK
  simpa only [dualCodegree,map_sum,map_mul] using inK

/-- The same argument applies to a character of the signed quotient,
including characters with nonreal values on dual pairs. -/
theorem signedCodegree_conjugate_mem_dimensionField (d : SimpleClass C → ℂ)
    (unit : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i * d j = ∑ l, (signedCoefficient C i j l : ℂ) * d l)
    (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (∑ i, d i * d (fusionDualClass ℂ i)) ∈ dimensionField C := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let e (i : SimpleClass C) := σ (d i)
  obtain ⟨ρ,h⟩ := signedCodegree_lift e (by simp [e,unit])
    (fun i j => by simpa [e] using congrArg σ (prod i j))
  have mem := halfCodegree_mem_dimensionField ρ
  rw [h,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ)≠0)] at mem
  simpa only [map_sum,map_mul,e] using mem

/-- The splitting field inside ℂ of the intrinsic dimension has degree at
most the rank. This includes all complex roots of the minimal polynomial. -/
theorem intrinsicSplittingField_degree_le_rank (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    Module.finrank ℚ (adjoin ℚ {z : ℂ | Polynomial.aeval z (minpoly ℤ (categoricalDimOfIso ℂ s))=0}) ≤
      Fintype.card (SimpleClass C) := by
  let : FiniteDimensional ℚ (dimensionField C) := dimensionField_finite C
  apply (finrank_le_of_le_right (E := dimensionField C) _).trans (dimensionField_degree_le_rank C)
  apply adjoin_le_iff.mpr
  intro z hz
  obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root (intrinsicDimension_isIntegral s) hz
  exact intrinsicConjugate_mem_dimensionField s σ

end CatLib.IntrinsicSphericalization
