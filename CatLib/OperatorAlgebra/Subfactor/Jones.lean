/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:19:51 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Expectation

/-! # From finite Hilbert-module dimension to a Pimsner–Popa basis -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open ContinuousLinearMap

variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
  {F : Standard N} {G : Standard M}

namespace FiniteIndex
variable {S : Embedding F G} (D : FiniteIndex S)

theorem synthesis (i : Fin D.n) :
    D.U i = (G.R (D.b i)).comp S.J := by
  apply ContinuousLinearMap.ext
  apply congrFun
  exact F.ext (by fun_prop) (by fun_prop) fun a => by rw [D.column,comp_apply,S.embed,G.right]

theorem analysis (i : Fin D.n) (x : M) :
    adjoint (D.U i) (G.v x) = F.v (S.expectation (x * star (D.b i))) := by
  rw [D.synthesis,adjoint_comp,comp_apply,G.adjR,G.right,S.vector]

/-- Algebraic reconstruction from the Hilbert space resolution. -/
def basis : Basis S.tracial where
  size := D.n
  b := D.b
  expand x := by
    apply G.faithful
    change G.v (∑ i, S.ι (S.expectation (x * star (D.b i))) * D.b i) = G.v x
    rw [map_sum]
    simpa only [D.analysis,D.column] using D.total (G.v x)

theorem basis_index : D.basis.index = D.index := by
  change ∑ i, (F.tr (S.expectation (D.b i * star (D.b i)))).re = _
  exact Finset.sum_congr rfl fun i _ => by
    rw [S.preserve,← G.norm_sq,show G.v (D.b i) = D.w i from (D.bounded i).choose_spec]

/-- Hilbert module dimension does not depend on the finite free
amplification or the choice of the isometric intertwiner. -/
theorem index_eq (E : FiniteIndex S) : D.index = E.index :=
  D.basis_index.symm.trans ((D.basis.index_eq E.basis).trans E.basis_index)

end FiniteIndex

end CatLib.Subfactor
