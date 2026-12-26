/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:20:45 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Changing the indexing type of a projective representation

An equivalence of labels identifies the two general linear groups and
takes the center onto the center. This gives an equivalence on PGL without
choosing representatives of projective matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix
open scoped MatrixGroups

variable (k : Type*) [CommRing k] {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J)

/-- Change labels simultaneously on both matrix indices. -/
def reindexGL : GL I k ≃* GL J k :=
  Units.mapEquiv (Matrix.reindexRingEquiv k e).toMulEquiv

@[simp] theorem reindexGL_val (A : GL I k) :
    (reindexGL k e A).val = Matrix.reindex e e A.val := rfl

@[simp] theorem reindexGL_symm_val (A : GL J k) :
    ((reindexGL k e).symm A).val = Matrix.reindex e.symm e.symm A.val := rfl

/-- Change labels on projective matrices, compatibly with the quotient. -/
def reindexPGL : PGL(I,k) ≃* PGL(J,k) :=
  QuotientGroup.congr _ _ (reindexGL k e) (Subgroup.map_center_eq _)

@[simp] theorem reindexPGL_mk (A : GL I k) :
    reindexPGL k e (ProjGenLinGroup.mk A) = ProjGenLinGroup.mk (reindexGL k e A) := rfl

@[simp] theorem reindexPGL_symm_mk (A : GL J k) :
    (reindexPGL k e).symm (ProjGenLinGroup.mk A) =
      ProjGenLinGroup.mk ((reindexGL k e).symm A) := rfl

/-- Relabeling projective matrices preserves the kernel of any action. -/
theorem reindexPGL_ker {G : Type*} [Group G] (ρ : G →* PGL(I,k)) :
    ((reindexPGL k e).toMonoidHom.comp ρ).ker = ρ.ker := by
  ext g
  simp [MonoidHom.mem_ker]

end CatLib
