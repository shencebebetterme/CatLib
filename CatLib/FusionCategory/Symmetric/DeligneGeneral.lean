/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:49:02 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.DimensionParity
public import CatLib.FusionCategory.Symmetric.ProperCondensation
public import CatLib.FusionCategory.Symmetric.CondensationInduction

/-! # Symmetric fiber functors in characteristic zero

Combine finite generation of scalar evaluations with condensation
induction. No choice of embedding of the field or prior choice of a
fiber functor is needed. The sign grading supplies the super case.
-/

@[expose] public section
namespace CatLib
open CategoryTheory FusionCenter

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

/-- EGNO 9.9.22(i). Positivity suffices for a symmetric fiber functor. -/
theorem IsPositiveSymmetricOver.isTannakian (pos : IsPositiveSymmetricOver k C) :
    IsTannakian k C :=
  isTannakian_of_proper_condensation_over k (fun _ _ _ _ h => h.not_anisotropic) C pos

/-- The symmetric fiber functor computes dimensions as vector space ranks. -/
theorem isTannakian_iff_positive_over : IsTannakian k C ↔ IsPositiveSymmetricOver k C := by
  refine ⟨?_, IsPositiveSymmetricOver.isTannakian⟩
  rintro ⟨F,_,hF⟩ i
  exact ⟨_, hF.symmetricDimension_eq_finrank i.rep⟩

variable (k C)

/-- A parity correction with an ordinary symmetric fiber functor. -/
theorem exists_tannakian_koszul :
    ∃ p : Parity C, letI := p.koszul k; IsTannakian k C := by
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k C
  refine ⟨p,?_⟩
  let := p.koszul k
  exact IsPositiveSymmetricOver.isTannakian hp

/-- EGNO 9.9.26(i). Every symmetric fusion category over an algebraically
closed field of characteristic zero admits a super fiber functor. -/
theorem isSuperTannakian_of_symmetric_over : IsSuperTannakian k C := by
  obtain ⟨p,h⟩ := exists_tannakian_koszul k C
  exact p.isSuperTannakian_of_koszul k h

end CatLib