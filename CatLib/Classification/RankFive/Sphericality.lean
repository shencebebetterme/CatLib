/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:50:33 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticDeficit
public import CatLib.Classification.RankFive.QuarticDeficit

/-!
# Sphericality and Galois pseudo-unitarity in rank five

Use the signed character descent of S. Palcoux, *Grothendieck rings
of complex fusion categories: rank 5*, §§3–6 (Hexagon 2611.00986v3).
If no conjugate realizes the Perron dimension then a maximal conjugate
yields a strict deficit. The only remaining degrees are two and four,
and the character and indicator inequalities exclude both.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Every complex fusion category of rank five admits a spherical structure,
and some Galois conjugate of it is pseudo-unitary. -/
theorem galois_pseudoUnitary_of_rank_five [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C := by
  by_cases wi : IsWeaklyIntegralFusion (C := C) ℂ
  · have pu := pseudoUnitary_of_weaklyIntegral wi
    refine ⟨spherical_of_pseudoUnitary pu,1,?_⟩
    obtain ⟨s,h⟩ := pu
    exact pseudoUnitary_conjugate_of_dimension 1 s h
  let s := simpleDoubleDualIso (C := C) ℂ
  rcases pseudoUnitary_or_maximal_conjugate s with win|⟨γ,h⟩
  · exact win
  let := SimpleClass.fintype ℂ (Cover C)
  let := Fintype.ofEquiv (SimpleClass C) (signedRowEquiv rank)
  simp_rw [← signedDimensionCharacter_codegree C s] at h
  have p : SignedDeficit C γ :=
    ⟨SignedProfileData.of_rank_five rank wi γ (fun σ => (h σ).1),rank,wi,fun σ => (h σ).2⟩
  rcases p.degree_cases with deg|deg
  · exact (p.no_quadratic deg).elim
  · exact (p.no_quartic deg).elim

/-- The rank statement without auxiliary enumerations of simple objects. -/
theorem spherical_and_pseudoUnitary (rank : Nat.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C := by
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card] at rank
  exact galois_pseudoUnitary_of_rank_five rank

/-- In rank five, the intrinsic dimension has the global Perron dimension
among its Galois conjugates. -/
theorem dimension_of_rank_five (rank : Nat.card (SimpleClass C) = 5)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨σ,pos⟩ := (spherical_and_pseudoUnitary rank).2
  exact ⟨σ,(pseudoUnitary_conjugate_iff_dimension σ s).mp pos⟩

/-- Every complex fusion category of rank five admits a spherical structure. -/
theorem spherical_of_rank_five (rank : Nat.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C := (spherical_and_pseudoUnitary rank).1

end CatLib.RankFive
