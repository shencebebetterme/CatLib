/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:33:17 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Amplification
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Jones index in a tower of finite factors

Compose the columns of finite Hilbert-module presentations. Taking
the vector trace of each diagonal coefficient of the upper inclusion
multiplies its value by the dimension of the lower inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical InnerProductSpace
open ContinuousLinearMap
set_option backward.isDefEq.respectTransparency false

variable {N M P : Type} [CStarAlgebra N] [CStarAlgebra M] [CStarAlgebra P]
    {F : Standard N} {G : Standard M} {H : Standard P}
    {S : Embedding F G} {T : Embedding G H}

/-- The composite of two trace-preserving embeddings. -/
def Embedding.comp (T : Embedding G H) (S : Embedding F G) : Embedding F H where
  ι := T.ι.comp S.ι
  trace a := (T.trace _).trans (S.trace a)

namespace FiniteIndex
variable (E : FiniteIndex T) (D : FiniteIndex S)

/-- The composite of two finite-index inclusions has finite index. -/
def comp : FiniteIndex (T.comp S) where
  n := E.n * D.n
  U i := let p : Fin E.n × Fin D.n := finProdFinEquiv.symm i
         (E.U p.1).comp (D.U p.2)
  intertwines i a ξ := by simp [D.intertwines,E.intertwines,Embedding.comp]
  total ξ := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simpa only [Equiv.symm_apply_apply, adjoint_comp, comp_apply, ← map_sum, D.total] using
      E.total ξ

theorem norm_sum_column (j : Fin E.n) :
    ∑ i, ‖E.U j (D.w i)‖ ^ 2 = ‖E.w j‖ ^ 2 * D.index := by
  obtain ⟨a,ha⟩ := E.coefficient j j 1
  have eq (ξ : G.H) : ‖E.U j ξ‖ ^ 2 = (⟪ξ,G.R a ξ⟫_ℂ).re := by
    rw [← ha,entry,comp_apply,comp_apply,H.rone,adjoint_inner_right,
      norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  have h := congrArg Complex.re (D.trace_eq a)
  simpa [eq,w,Standard.vectorTrace,G.right,G.inner] using h

theorem index_comp : (E.comp D).index = E.index * D.index := by
  unfold index
  change (∑ i : Fin (E.n * D.n), ‖(E.comp D).w i‖ ^ 2) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    simpa only [index,w,comp,Equiv.symm_apply_apply,comp_apply] using E.norm_sum_column D j


/-- The part of the Hilbert frame orthogonal to the smaller factor
accounts for the excess over index one. -/
theorem index_sub_one :
    D.index - 1 = ∑ i, ‖G.v (D.b i) - G.v (S.ι (S.expectation (D.b i)))‖ ^ 2 := by
  have hsum : ∑ i, ‖adjoint (D.U i) (G.v 1)‖ ^ 2 = 1 := by
    calc
      _ = (⟪G.v 1,∑ i, D.U i (adjoint (D.U i) (G.v 1))⟫_ℂ).re := by
        rw [inner_sum, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← adjoint_inner_left, norm_sq_eq_re_inner (𝕜:=ℂ)]
        rfl
      _ = 1 := by rw [D.total,G.inner,star_one,mul_one,G.normalized,Complex.one_re]
  unfold index
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ‖adjoint (D.U i) (G.v 1)‖ ^ 2 = ‖F.v (S.expectation (D.b i))‖ ^ 2 := by
    rw [D.analysis,one_mul,S.adj,F.norm_sq,F.norm_sq,star_star,F.cyclic]
  rw [e, ← (D.bounded i).choose_spec]
  change ‖G.v (D.b i)‖ ^ 2 - _ = _
  rw [norm_sub_sq (𝕜:=ℂ), S.norm, ← S.embed, ← adjoint_inner_left, ← S.vector,
    ← norm_sq_eq_re_inner]
  ring

/-- Index one is equivalent to equality of the factors. -/
theorem index_eq_one_iff : D.index = 1 ↔ Function.Surjective S.ι := by
  rw [← sub_eq_zero, D.index_sub_one, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, G.faithful.eq_iff]
  constructor
  · intro h x
    refine ⟨∑ i, S.expectation (x * star (D.b i)) * S.expectation (D.b i), ?_⟩
    rw [map_sum]
    simp_rw [map_mul, ← h]
    exact D.basis.expand x
  · intro h i
    obtain ⟨a,ha⟩ := h (D.b i)
    rw [← ha]
    exact congrArg S.ι (S.tracial.expect a).symm

end FiniteIndex

/-- Multiplicativity of the Jones index, with arbitrary presentations
on all three inclusions. -/
theorem Embedding.Amplification.jonesIndex_comp (B : T.Amplification) (A : S.Amplification)
    (C : (T.comp S).Amplification) : C.jonesIndex = B.jonesIndex * A.jonesIndex := by
  rw [C.index_eq,B.index_eq,A.index_eq,C.finite.index_eq (B.finite.comp A.finite),
    FiniteIndex.index_comp]

theorem Embedding.Amplification.jonesIndex_eq_one_iff (A : S.Amplification) :
    A.jonesIndex = 1 ↔ Function.Surjective S.ι := by
  rw [A.index_eq,A.finite.index_eq_one_iff]

end CatLib.Subfactor
