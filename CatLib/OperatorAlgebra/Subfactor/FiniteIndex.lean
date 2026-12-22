/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:18:07 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.VectorTrace

/-! # Finite-index inclusions in tracial standard form -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open ContinuousLinearMap

/-- A trace-preserving inclusion in standard form. -/
structure Embedding {N M : Type} [CStarAlgebra N] [CStarAlgebra M] (F : Standard N) (G : Standard M) where
  ι : N →⋆ₐ[ℂ] M
  trace (a : N) : G.tr (ι a) = F.tr a

variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
  {F : Standard N} {G : Standard M}

variable (S : Embedding F G)

/-- A finite Hilbert-module presentation of L²(M) over N. Equivalently,
the column of adjoints is an isometric intertwiner into a finite sum
of copies of L²(N). No algebra elements or expectation are supplied. -/
structure FiniteIndex where
  n : ℕ
  U : Fin n → (F.H →L[ℂ] G.H)
  intertwines (i) (a : N) (ξ : F.H) : U i (F.L a ξ) = G.L (S.ι a) (U i ξ)
  total (ξ : G.H) : ∑ i, U i (adjoint (U i) ξ) = ξ

theorem adjoint_intertwines (V : F.H →L[ℂ] G.H)
    (h : ∀ a ξ, V (F.L a ξ) = G.L (S.ι a) (V ξ)) (a : N) (ξ : G.H) :
    adjoint V (G.L (S.ι a) ξ) = F.L a (adjoint V ξ) := by
  apply ext_inner_right ℂ
  intro η
  rw [adjoint_inner_left,← adjoint_inner_right,G.adjL,← map_star,← h,
    ← adjoint_inner_right,F.adjL,adjoint_inner_left]

namespace FiniteIndex
variable {S} (D : FiniteIndex S)

def w (i : Fin D.n) := D.U i (F.v 1)

def entry (i j : Fin D.n) (a : M) : F.H →L[ℂ] F.H :=
  (adjoint (D.U i)).comp ((G.R a).comp (D.U j))

theorem coefficient (i j : Fin D.n) (a : M) : ∃ b : N, D.entry i j a = F.R b := by
  apply F.commL
  intro c ξ
  simp only [entry,comp_apply,D.intertwines,← G.commute,adjoint_intertwines S _ (D.intertwines i)]

theorem exchange (i j : Fin D.n) (a b : M) :
    ⟪D.w i,G.R b (D.U j (adjoint (D.U j) (G.R a (D.w i))))⟫_ℂ =
    ⟪D.w j,G.R a (D.U i (adjoint (D.U i) (G.R b (D.w j))))⟫_ℂ := by
  unfold w
  rw [← adjoint_inner_right,← adjoint_inner_right (D.U j)]
  change ⟪F.v 1,D.entry i j b (D.entry j i a (F.v 1))⟫_ℂ =
    ⟪F.v 1,D.entry j i a (D.entry i j b (F.v 1))⟫_ℂ
  obtain ⟨x,e⟩ := D.coefficient i j b
  obtain ⟨y,h⟩ := D.coefficient j i a
  simp only [e,h,F.right,F.inner,star_one,one_mul,mul_one]
  exact F.cyclic _ _

theorem product (a b : M) :
    G.vectorTrace D.w (a*b) =
      ∑ i, ∑ j, ⟪D.w i,G.R b (D.U j (adjoint (D.U j) (G.R a (D.w i))))⟫_ℂ := by
  change ∑ i, ⟪D.w i,G.R (a*b) (D.w i)⟫_ℂ = _
  exact Finset.sum_congr rfl fun i _ => by rw [G.rmul,← inner_sum,← map_sum,D.total]

theorem cyclic (a b : M) : G.vectorTrace D.w (a*b) = G.vectorTrace D.w (b*a) := by
  rw [D.product,D.product,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => D.exchange _ _ _ _


/-- Murray–von Neumann dimension as the sum of traces of the diagonal
entries of the range projection of the column of adjoints. -/
def index : ℝ := ∑ i, ‖D.w i‖ ^ 2

theorem trace_eq (a : M) : G.vectorTrace D.w a = G.tr a * (D.index : ℂ) := by
  rw [G.unique_trace D.w D.cyclic]
  have e : G.vectorTrace D.w 1 = (D.index : ℂ) := by
    simp [Standard.vectorTrace,index,G.rone,inner_self_eq_norm_sq_to_K]
  rw [e]

theorem norm_sum (x : M) : ∑ i, ‖G.R x (D.w i)‖^2 = ‖G.v x‖^2 * D.index := by
  have h := congrArg Complex.re (D.trace_eq (x * star x))
  change (∑ i, ⟪D.w i,G.R (x * star x) (D.w i)⟫_ℂ).re = _ at h
  rw [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    ← G.norm_sq] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [G.rmul,← G.adjR,adjoint_inner_right,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem bounded (i : Fin D.n) : ∃ b : M, G.v b = D.w i := by
  apply G.bounded
  refine ⟨Real.sqrt D.index, fun x => ?_⟩
  have le : ‖G.R x (D.w i)‖ ^ 2 ≤ ∑ j, ‖G.R x (D.w j)‖ ^ 2 :=
    Finset.single_le_sum (f:=fun j => ‖G.R x (D.w j)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [D.norm_sum] at le
  have nn : 0 ≤ D.index := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt nn,mul_comm]; exact le) (by positivity)

def b (i : Fin D.n) := (D.bounded i).choose

theorem column (i : Fin D.n) (a : N) : D.U i (F.v a) = G.v (S.ι a * D.b i) := by
  rw [← G.left,show G.v (D.b i) = D.w i from (D.bounded i).choose_spec,w,
    ← D.intertwines,F.left,mul_one]

end FiniteIndex

end CatLib.Subfactor
