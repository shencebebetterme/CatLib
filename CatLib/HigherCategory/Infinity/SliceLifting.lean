/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.OpDuality
public import CatLib.HigherCategory.Infinity.CofinalAdjoint
public import CatLib.HigherCategory.Infinity.NerveFibration
public import CatLib.HigherCategory.SimplicialSet.HomSpaceNerve
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.Fintype.Order

@[expose] public section
/-! # Maps into the alternative slice and their liftings -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C D : SSet.{u}}

section Glue

variable {B W : SSet.{u}} (S : B.Subcomplex) (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ W) (g₀ g₁ : B ⟶ W)

/-- The simplex of `Δ[1]` in dimension `d` all of whose vertices are `i`. -/
def endSimplex (d : SimplexCategoryᵒᵖ) (i : Fin 2) : (Δ[1] : SSet.{u}).obj d :=
  (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm i)

/-- Simplicial operators keep the constant simplices of `Δ[1]`. -/
theorem map_endSimplex {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (i : Fin 2) :
    (Δ[1] : SSet.{u}).map φ (endSimplex d i) = endSimplex d' i := by
  unfold endSimplex
  rw [← Functor.map_comp_apply]
  rfl

/-- The two constant simplices of `Δ[1]` differ. -/
theorem endSimplex_zero_ne_one (d : SimplexCategoryᵒᵖ) :
    endSimplex.{u} d 0 ≠ endSimplex d 1 := fun h ↦
  absurd (congrArg (fun t : (Δ[1] : SSet.{u}).obj d ↦ (stdSimplex.objEquiv t).toOrderHom 0) h)
    (show (0 : Fin 2) ≠ 1 by decide)

/-- A simplex of the boundary of `Δ[1]` is constant. -/
theorem exists_eq_endSimplex_of_mem_boundary {d : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj d}
    (ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d) : ∃ i, t = endSimplex d i := by
  obtain ⟨⟨m⟩⟩ := d
  by_contra hne
  push Not at hne
  refine ht fun i ↦ ?_
  by_contra hi
  push Not at hi
  refine hne (1 - i) (stdSimplex.ext _ _ fun j ↦ ?_)
  change t j = 1 - i
  have key : ∀ a i : Fin 2, a ≠ i → a = 1 - i := by decide
  exact key _ _ (hi j)

open Classical in
/-- The value on a simplex of `B ⊗ Δ[1]` lying in the union of `S ⊗ Δ[1]` and the two ends. -/
noncomputable def glueEndsApp (d : SimplexCategoryᵒᵖ)
    (y : (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) : W.obj d :=
  if h₀ : y.1.2 = endSimplex d 0 then g₀.app d y.1.1
  else if h₁ : y.1.2 = endSimplex d 1 then g₁.app d y.1.1
  else G.app d (⟨y.1.1, ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).resolve_left fun h ↦ by
    obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
    fin_cases i
    · exact h₀ hi
    · exact h₁ hi⟩, y.1.2)

/-- A map on the union of `S ⊗ Δ[1]` and the two ends of `B ⊗ Δ[1]` with prescribed parts. -/
theorem exists_glueEnds (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁) :
    ∃ f : (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ W,
      (∀ d y, y.1.2 = endSimplex d 0 → f.app d y = g₀.app d y.1.1) ∧
      (∀ d y, y.1.2 = endSimplex d 1 → f.app d y = g₁.app d y.1.1) ∧
      ∀ d y (hy : y.1.1 ∈ S.obj d), f.app d y = G.app d (⟨y.1.1, hy⟩, y.1.2) := by
  have hG₀ : ∀ d (b : (S : SSet.{u}).obj d), G.app d (b, endSimplex d 0) = g₀.app d b.1 :=
    fun d b ↦ congrArg (fun φ : (S : SSet.{u}) ⟶ W ↦ φ.app d b) h₀
  have hG₁ : ∀ d (b : (S : SSet.{u}).obj d), G.app d (b, endSimplex d 1) = g₁.app d b.1 :=
    fun d b ↦ congrArg (fun φ : (S : SSet.{u}) ⟶ W ↦ φ.app d b) h₁
  have hv₀ : ∀ d y, y.1.2 = endSimplex d 0 → glueEndsApp S G g₀ g₁ d y = g₀.app d y.1.1 :=
    fun d y h ↦ dite_eq_left h
  have hv₁ : ∀ d y, y.1.2 = endSimplex d 1 → glueEndsApp S G g₀ g₁ d y = g₁.app d y.1.1 :=
    fun d y h ↦ (dite_eq_right fun h' ↦ endSimplex_zero_ne_one d (h'.symm.trans h)).trans (dite_eq_left h)
  have hv : ∀ d y (hy : y.1.1 ∈ S.obj d),
      glueEndsApp S G g₀ g₁ d y = G.app d (⟨y.1.1, hy⟩, y.1.2) := by
    intro d y hy
    by_cases e₀ : y.1.2 = endSimplex d 0
    · rw [hv₀ d y e₀, e₀]
      exact (hG₀ d ⟨y.1.1, hy⟩).symm
    · by_cases e₁ : y.1.2 = endSimplex d 1
      · rw [hv₁ d y e₁, e₁]
        exact (hG₁ d ⟨y.1.1, hy⟩).symm
      · exact (dite_eq_right e₀).trans (dite_eq_right e₁)
  refine ⟨{ app := fun d ↦ ↾(glueEndsApp S G g₀ g₁ d)
            naturality := fun d d' φ ↦ ?_ }, hv₀, hv₁, hv⟩
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  change glueEndsApp S G g₀ g₁ d' _ = W.map φ (glueEndsApp S G g₀ g₁ d y)
  by_cases e₀ : y.1.2 = endSimplex d 0
  · rw [hv₀ d y e₀, hv₀ d' _ ((congrArg _ e₀).trans (map_endSimplex φ 0))]
    exact NatTrans.naturality_apply g₀ φ y.1.1
  · by_cases e₁ : y.1.2 = endSimplex d 1
    · rw [hv₁ d y e₁, hv₁ d' _ ((congrArg _ e₁).trans (map_endSimplex φ 1))]
      exact NatTrans.naturality_apply g₁ φ y.1.1
    · have hy : y.1.1 ∈ S.obj d :=
        ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).resolve_left fun h ↦ by
          obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
          fin_cases i
          · exact e₀ hi
          · exact e₁ hi
      rw [hv d y hy]
      refine (hv d' ((S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).map φ y)
        (S.map φ hy)).trans ?_
      exact NatTrans.naturality_apply G φ
        ((⟨y.1.1, hy⟩, y.1.2) : ((S : SSet.{u}) ⊗ Δ[1]).obj d)

end Glue

end InfinityCat
