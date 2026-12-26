/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.Boundary
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.Products

@[expose] public section
/-! # Transport along edges for coCartesian fibrations -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HomotopicalAlgebra

namespace InfinityCat

section

variable {X S Y : SSet.{u}}

/-- The horn `Λ[1, 0]` consists of the vertex `0` of `Δ[1]` and its degeneracies. -/
lemma horn_one_zero_ι :
    (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι = const (stdSimplex.obj₀Equiv.symm 0) := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨x, hx⟩ := x
  refine stdSimplex.ext _ _ fun j ↦ ?_
  change x j = 0
  have h2 : ∀ y : Fin (1 + 1), y = 0 ∨ y = 1 := by decide
  obtain h0 | h1 := h2 (x j)
  · exact h0
  · refine absurd ?_ hx
    rw [Set.eq_univ_iff_forall]
    intro k
    obtain rfl | rfl := h2 k
    · exact Or.inr rfl
    · exact Or.inl ⟨j, h1⟩

/-- The vertex `0` of `Δ[1]`, as a vertex of the horn `Λ[1, 0]`. -/
def hornZeroVertex : (Λ[1, 0] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff]
    intro h
    have h1 : (1 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))) ∪ {0} := h ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ | h1 := h1
    · exact absurd (show (0 : Fin 2) = 1 from hj) (by decide)
    · exact absurd h1 (by decide)⟩

/-- Every simplex of the horn `Λ[1, 0]` is a degeneracy of its vertex. -/
lemma horn_one_zero_eq {n : SimplexCategoryᵒᵖ} (x : (Λ[1, 0] : SSet.{u}).obj n) :
    x = (Λ[1, 0] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op hornZeroVertex := by
  apply Subtype.ext
  exact (congrFun (congrArg (fun f : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] ↦ (f.app n : _ → _))
    horn_one_zero_ι) x)

/-- Two maps out of the horn `Λ[1, 0]` that agree on its vertex are equal. -/
lemma horn_one_zero_hom_ext {σ σ' : (Λ[1, 0] : SSet.{u}) ⟶ Y}
    (h : σ.app _ hornZeroVertex = σ'.app _ hornZeroVertex) : σ = σ' := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [horn_one_zero_eq x]
  exact (NatTrans.naturality_apply σ _ _).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply σ' _ _).symm)

end

end InfinityCat
