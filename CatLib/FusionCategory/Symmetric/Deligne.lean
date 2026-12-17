/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:21:26 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.ProperCondensation
public import CatLib.FusionCategory.Symmetric.CondensationInduction

/-!
# Deligne's theorem for symmetric fusion categories over ℂ

For a positive symmetry, detect a nonunit simple in a connected étale
algebra and pass to its local modules. The global dimension strictly
decreases, and the free module functor pulls back a symmetric fiber
functor. For a general symmetry the ratio of spherical pivots gives
the parity correction. Tannaka reconstruction then produces a finite
group with a central involution.

References: Deligne, *Catégories tensorielles* (2002), and Etingof,
Gelaki, Nikshych and Ostrik, *Tensor Categories*, Theorem 9.9.26.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Tannaka
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

/-- Positivity alone supplies a symmetric fiber functor. -/
theorem IsPositiveSymmetric.isTannakian (pos : IsPositiveSymmetric C) : IsTannakian ℂ C :=
  isTannakian_of_proper_condensation (fun _ _ _ _ h => h.not_anisotropic) C pos

/-- The ordinary Tannakian case is exactly `dim(Xᵢ) = FPdim(Xᵢ)` for all simples. -/
theorem isTannakian_iff_positive : IsTannakian ℂ C ↔ IsPositiveSymmetric C :=
  ⟨IsTannakian.positive, IsPositiveSymmetric.isTannakian⟩

variable (C)

/-- Deligne's theorem. Every symmetric fusion category over `ℂ` admits
a super fiber functor, with no chosen fiber functor or parity in the input. -/
theorem isSuperTannakian_of_symmetric : IsSuperTannakian ℂ C := by
  obtain ⟨p,h⟩ := exists_positive_symmetry C
  refine p.isSuperTannakian_of_koszul ℂ ?_
  let := p.koszul ℂ
  exact IsPositiveSymmetric.isTannakian h

/-- Classification of complex symmetric fusion categories. The braiding
on `Rep(G,u)` inserts a minus sign on two odd vectors, where `u` acts by `−1`. -/
theorem exists_super_rep_equivalence :
    ∃ (G : Type) (_ : Group G), Finite G ∧
      ∃ (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
        letI : BraidedCategory (FDRep ℂ G) := (representationSymmetry ℂ u hu sq).toBraidedCategory
        Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ G)) :=
  (isSuperTannakian_iff_exists_fdRep C).mp (isSuperTannakian_of_symmetric C)

end CatLib
