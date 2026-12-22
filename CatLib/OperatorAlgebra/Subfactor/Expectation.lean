/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:19:12 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.FiniteIndex
public import CatLib.OperatorAlgebra.Subfactor.Basis

/-! # Conditional expectation by compression to the smaller tracial Hilbert space -/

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

theorem norm (a : N) : ‖G.v (S.ι a)‖ = ‖F.v a‖ := by
  have e : ‖G.v (S.ι a)‖^2 = ‖F.v a‖^2 := by
    rw [G.norm_sq,F.norm_sq,← map_star,← map_mul,S.trace]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

def inclusion : F.H →ₗᵢ[ℂ] G.H :=
  (G.v.comp S.ι.toAlgHom.toLinearMap).extendOfIsometry F.dense S.norm

abbrev J := S.inclusion.toContinuousLinearMap

theorem embed (a : N) : S.J (F.v a) = G.v (S.ι a) :=
  LinearMap.extendOfIsometry_eq _ F.dense S.norm a

theorem interL (a : N) (ξ : F.H) : S.J (F.L a ξ) = G.L (S.ι a) (S.J ξ) := by
  suffices h : (fun z => S.J (F.L a z)) = fun z => G.L (S.ι a) (S.J z) from congrFun h ξ
  exact F.ext (by fun_prop) (by fun_prop) fun z => by simp [S.embed,F.left,G.left]

theorem interR (a : N) (ξ : F.H) : S.J (F.R a ξ) = G.R (S.ι a) (S.J ξ) := by
  suffices h : (fun z => S.J (F.R a z)) = fun z => G.R (S.ι a) (S.J z) from congrFun h ξ
  exact F.ext (by fun_prop) (by fun_prop) fun z => by simp [S.embed,F.right,G.right]

theorem compression (x : M) :
    ∃ a : N, (adjoint S.J).comp ((G.R x).comp S.J) = F.R a := by
  apply F.commL
  intro a ξ
  simp only [comp_apply,S.interL,← G.commute,adjoint_intertwines S S.J S.interL]

def expectation : M →ₗ[ℂ] N := by
  let e (x : M) := (S.compression x).choose
  have v (x : M) : F.v (e x) = adjoint S.J (G.v x) := by
    have h := congrArg (fun T : F.H →L[ℂ] F.H => T (F.v 1)) (S.compression x).choose_spec
    simpa [S.embed,F.right,G.right,e] using h.symm
  exact {
    toFun := e
    map_add' x y := F.faithful (by simp only [v,map_add])
    map_smul' c x := F.faithful (by simp only [v,map_smul,RingHom.id_apply]) }

theorem compressed (x : M) :
    (adjoint S.J).comp ((G.R x).comp S.J) = F.R (S.expectation x) :=
  (S.compression x).choose_spec

theorem vector (x : M) : F.v (S.expectation x) = adjoint S.J (G.v x) := by
  have h := congrArg (fun T : F.H →L[ℂ] F.H => T (F.v 1)) (S.compressed x)
  simpa [S.embed,F.right,G.right] using h.symm

theorem adj (x : M) : S.expectation (star x) = star (S.expectation x) := by
  have e := congrArg adjoint (S.compressed x)
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint,G.adjR,F.adjR,comp_assoc,S.compressed] at e
  apply F.faithful
  simpa [F.right] using congrArg (fun T : F.H →L[ℂ] F.H => T (F.v 1)) e

theorem preserve (x : M) : F.tr (S.expectation x) = G.tr x := by
  have h := adjoint_inner_right S.J (F.v 1) (G.v x)
  simpa [← S.vector,S.embed,F.inner,G.inner] using h


theorem left (a : N) (x : M) :
    S.expectation (S.ι a * x) = a * S.expectation x := by
  apply F.faithful
  rw [S.vector,← G.left,adjoint_intertwines S _ S.interL,← S.vector,F.left]

theorem right (x : M) (a : N) :
    S.expectation (x * S.ι a) = S.expectation x * a := by
  apply star_injective
  rw [← S.adj,star_mul,← map_star,S.left,S.adj,star_mul]

theorem one : S.expectation 1 = 1 := by
  apply F.faithful
  apply ext_inner_right ℂ
  intro ξ
  rw [S.vector,adjoint_inner_left]
  have h : S.J (F.v 1) = G.v 1 := by rw [S.embed,map_one]
  rw [← h]
  exact S.inclusion.inner_map_map _ _

def tracial : Inclusion N M where
  ι := S.ι
  E := S.expectation
  expect_one := S.one
  left := S.left
  right := S.right
  adjoint := S.adj
  tr := F.tr
  tr_adjoint := F.adjoint_trace
  normalized := F.normalized
  cyclic x y := by rw [S.preserve,S.preserve,G.cyclic]
  positive a := by rw [← F.norm_sq]; positivity
  faithful a h := by
    apply F.faithful
    rw [← F.norm_sq] at h
    simpa using h
  factor := G.center
  base_factor := F.center

end Embedding

end CatLib.Subfactor
