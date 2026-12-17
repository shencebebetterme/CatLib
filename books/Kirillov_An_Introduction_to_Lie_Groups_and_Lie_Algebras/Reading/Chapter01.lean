/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:47:20 +08:00
-/
module

public import CatLib.Analysis.SphericalLaplacian
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Chapter 1. Introduction -/

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib

section Chapter01

-- p. 11. SO(3,ℝ) is the motivating symmetry group, the determinant-one orthogonal
-- matrices acting on Euclidean three-space. The underlying abstract group is uncountable
-- and hence cannot be finitely generated.
#check Matrix.specialOrthogonalGroup (Fin 3) ℝ

-- p. 11. The Lie algebra is the tangent space at the identity. Left translation extends
-- tangent vectors to invariant fields, whose bracket is evaluated back at the identity.
#check GroupLieAlgebra
#check GroupLieAlgebra.bracket_def

-- p. 11. The introduction previews integration of Lie algebra morphisms (§3.8)
-- and the classification of complex semisimple Lie algebras by root systems (§7.9).

-- pp. 11–12. For a smooth function on S², extend along rays in ℝ³, apply the
-- Euclidean Laplacian, and restrict back to S². Constants give eigenvalue zero.
#check radialExtension_smul
#check sphericalLaplacian
#check sphericalLaplacian_const

-- p. 12. Rotation commutes with the spherical Laplacian. The algebraic consequence
-- applies to any commuting pair: B preserves each eigenspace of A (k = 1).
#check sphericalLaplacian_comp_linearIsometryEquiv
example {V : Type*} [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V)
    (h : Commute A B) (μ : ℂ) :
    Set.MapsTo B (A.eigenspace μ) (A.eigenspace μ) :=
  Module.End.mapsTo_genEigenspace_of_comm h μ 1

-- p. 12. Rotations about different axes need not commute. Three infinitesimal rotations
-- span their Lie algebra (Example 3.10). Decomposition into irreducible SO(3)-modules
-- gives the spherical harmonics and their eigenvalues in §4.9.

end Chapter01

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
