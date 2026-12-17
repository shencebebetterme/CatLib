/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Classification
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ModelDimensionBridge
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ModelDimensionOrbits

/-! # The global dimension dichotomy in rank four

The strengthened assertion of Theorem 3.1 of Dong–Palcoux–Plessis follows
here from the independently proved Table 1 classification. In a spherical
category both global dimensions annihilate the Casimir polynomial of its
based ring. The quotient is integral by central induction. On the fifteen
tables these facts determine the Galois orbit, with a single exception.
-/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Either a conjugate of the categorical dimension attains the Perron
dimension, or the three conclusions of the Fibonacci-product exception
hold. The comparison is independent of the chosen double-dual isomorphisms. -/
theorem rank_four_dimension_dichotomy (rank : Fintype.card (SimpleClass C)=4)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s)=(fusionGlobalFPDim (C:=C) ℂ:ℂ)) ∨
    (categoricalDimOfIso ℂ s=5 ∧ Model.fibonacciSquared.Represents C ∧
      fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2) := by
  obtain ⟨p,hs⟩ := spherical_of_rank_four rank
  obtain ⟨m,rep,_⟩ := classification_of_rank_four rank
  obtain ⟨hE,hD,sep,quot⟩ := ModelDimension.represented_dimension_data rank m rep p hs s
  rcases ModelDimension.dichotomy m hE hD sep quot with conj | ⟨rfl,dim,fp⟩
  · exact Or.inl conj
  · exact Or.inr ⟨dim,rep,fp⟩

/-- The Galois alternative of Theorem 3.1 constructs the conjugate fusion
structure on the original underlying monoidal category. The exceptional
alternative identifies the based ring and both global dimensions. -/
theorem rank_four_galois_dichotomy (rank : Fintype.card (SimpleClass C)=4)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C:=C) σ.toRingEquiv; IsPseudoUnitary C) ∨
    (categoricalDimOfIso ℂ s=5 ∧ Model.fibonacciSquared.Represents C ∧
      fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2) := by
  rcases rank_four_dimension_dichotomy rank s with ⟨σ,attains⟩ | exceptional
  · exact Or.inl ⟨σ,pseudoUnitary_conjugate_of_dimension σ s attains⟩
  · exact Or.inr exceptional

/-- Both assertions of Theorem 3.1, assuming only the rank of the category.
The categorical dimension is evaluated at the canonical simple comparisons. -/
theorem sphericality_and_galois_dichotomy (rank : Fintype.card (SimpleClass C)=4) :
    AdmitsSphericalStructure C ∧
      ((∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C:=C) σ.toRingEquiv; IsPseudoUnitary C) ∨
        (categoricalDimOfIso (D:=C) ℂ (FusionCenter.simpleDoubleDualIso ℂ)=5 ∧
          Model.fibonacciSquared.Represents C ∧ fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2)) :=
  ⟨spherical_of_rank_four rank,rank_four_galois_dichotomy rank (FusionCenter.simpleDoubleDualIso ℂ)⟩

end Papers.Rank4
