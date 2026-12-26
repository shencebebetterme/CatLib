/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Final vertices of comma categories of adjunctions.
-/
public import CatLib.HigherCategory.Infinity.CoCartesianTransport
public import CatLib.HigherCategory.Infinity.InvertibleEdge
public import CatLib.HigherCategory.Infinity.SliceLifting
public import CatLib.HigherCategory.Infinity.StronglyFinal
public import CatLib.HigherCategory.Infinity.SubcomplexGlue
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section
/-! # Final vertices of comma categories of adjunctions -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {E B R S : SSet.{u}}

/-- A strongly final vertex is a deformation retract. -/
theorem IsStronglyFinal.exists_contraction {t : E _⦋0⦌} (ht : IsStronglyFinal t) :
    ∃ H : E ⊗ Δ[1] ⟶ E, ι₀ ≫ H = 𝟙 E ∧ ι₁ ≫ H = SSet.const t ∧
      ((SSet.yonedaEquiv.symm t : Δ[0] ⟶ E) ▷ Δ[1]) ≫ H = SSet.const t := by
  let T : E.Subcomplex := Subcomplex.range (SSet.yonedaEquiv.symm t)
  have hT : T.ι = SSet.const t := by
    ext d ⟨y, z, hz⟩
    subst hz
    exact congrArg (fun φ : Δ[0] ⟶ E => φ.app d z) (SSet.yonedaEquiv_symm_zero t)
  obtain ⟨f, hf₀, hf₁, hfT⟩ := exists_glueEnds T (SSet.const t) (𝟙 E) (SSet.const t)
    (by rw [comp_const, Category.comp_id, hT]) (by rw [comp_const, comp_const])
  let A : (E ⊗ Δ[1]).Subcomplex := T.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨H, hH, -⟩ := IsFinalOver.exists_extension A
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (stdSimplex.isTerminalObj₀.from _) (π := stdSimplex.isTerminalObj₀.from E)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun m b _ hb => by
      intro k σ τ _ hlast
      have hb' : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) := fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨j, hj⟩ := not_not.1 hb' 1
      have h1 : b.2 (Fin.last (m + 1)) = 1 := le_antisymm (Fin.le_last _)
        (hj ▸ stdSimplex.monotone_apply b.2 (Fin.le_last j))
      obtain ⟨l, hl⟩ := ht k σ (hlast.trans ((hf₁ _ _ (SSet.stdSimplex.ext _ _ fun i => by
        fin_cases i
        exact h1)).trans (SSet.const_app_vertex t _)))
      exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (x : E.obj d) (i : Fin 2),
      (x, endSimplex d i) ∈ A.obj d := fun d x i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨H, ?_, ?_, ?_⟩
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hend d x 0⟩) hH).trans (hf₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hend d x 1⟩) hH).trans (hf₁ d _ rfl)
  · ext d ⟨z, s⟩
    exact (congrArg (fun φ => φ.app d ⟨((SSet.yonedaEquiv.symm t).app d z, s),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨z, rfl⟩)⟩) hH).trans
        (hfT d _ ⟨z, rfl⟩)

end InfinityCat
