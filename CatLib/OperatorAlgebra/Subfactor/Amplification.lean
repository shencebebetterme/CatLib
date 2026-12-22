/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:21:30 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Jones
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Murray–von Neumann dimension via the range projection of an isometry -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open ContinuousLinearMap

variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
  {F : Standard N} {G : Standard M}

namespace Embedding
variable (S : Embedding F G)

abbrev Copies (F : Standard N) (n : ℕ) := PiLp 2 (fun _ : Fin n => F.H)

/-- A finite Hilbert amplification, with the diagonal left action. -/
structure Amplification where
  n : ℕ
  V : G.H →ₗᵢ[ℂ] Copies F n
  linear (i : Fin n) (a : N) (ξ : G.H) : V (G.L (S.ι a) ξ) i = F.L a (V ξ i)

namespace Amplification
variable {S} (A : Amplification S)

def row (i : Fin A.n) : G.H →L[ℂ] F.H :=
  (PiLp.proj 2 _ i).comp A.V.toContinuousLinearMap

theorem intertwines (i : Fin A.n) (a : N) (ξ : F.H) :
    adjoint (A.row i) (F.L a ξ) = G.L (S.ι a) (adjoint (A.row i) ξ) := by
  apply ext_inner_right ℂ
  intro η
  rw [adjoint_inner_left,← adjoint_inner_right,← adjoint_inner_right (G.L _),
    adjoint_inner_left,F.adjL,G.adjL,← map_star]
  exact congrArg (fun z => ⟪ξ,z⟫_ℂ) (A.linear i (star a) η).symm

theorem resolve (ξ : G.H) : ∑ i, adjoint (A.row i) (A.row i ξ) = ξ := by
  apply ext_inner_right ℂ
  intro η
  rw [sum_inner,← A.V.inner_map_map ξ η,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => adjoint_inner_left _ _ _

def finite : FiniteIndex S where
  n := A.n
  U i := adjoint (A.row i)
  intertwines := A.intertwines
  total ξ := by simp_rw [adjoint_adjoint]; exact A.resolve ξ

abbrev projection := A.V.toContinuousLinearMap.comp (adjoint A.V.toContinuousLinearMap)

def column (i : Fin A.n) : Copies F A.n := PiLp.single 2 i (F.v 1)

/-- Sum of diagonal matrix coefficients of the range projection,
using the unit vector in the tracial representation of N. -/
def jonesIndex : ℝ := ∑ i, (⟪A.column i,A.projection (A.column i)⟫_ℂ).re

theorem row_adjoint (i : Fin A.n) :
    adjoint A.V.toContinuousLinearMap (A.column i) = adjoint (A.row i) (F.v 1) := by
  apply ext_inner_right ℂ
  intro η
  rw [adjoint_inner_left,adjoint_inner_left,PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [column,row]
  · intro j _ h
    simp [column,h]
  · simp

theorem index_eq : A.jonesIndex = A.finite.index := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (⟪A.column i,A.V.toContinuousLinearMap (adjoint A.V.toContinuousLinearMap
    (A.column i))⟫_ℂ).re = ‖adjoint (A.row i) (F.v 1)‖ ^ 2
  rw [← adjoint_inner_left,A.row_adjoint,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

end Amplification
end Embedding

end CatLib.Subfactor
