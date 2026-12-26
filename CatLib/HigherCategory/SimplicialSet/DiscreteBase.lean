/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.InfinityTwo.Basic
public import CatLib.HigherCategory.Discrete
public import CatLib.HigherCategory.KanReplacementFunctor
public import CatLib.HigherCategory.Infinity.SliceLifting
public import CatLib.HigherCategory.SimplicialSet.KanHomotopy
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.AlgebraicTopology.ModelCategory.Cylinder
public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.ULift
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section
/-! # Weak equivalences over a discrete base -/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

namespace DiscreteBase

variable {I : Type u} {A : SSet.{u}} (π : A ⟶ HigherCat.discrete.obj I)

/-- The fibre over a point of a discrete base. -/
def fibre (i : I) : A.Subcomplex where
  obj n := {x | π.app n x = i}
  map := fun f x (hx : π.app _ x = i) => (HigherCat.discrete_app_map π f x).trans hx

/-- Maps on the fibres over the points of a discrete base glue. -/
theorem exists_glue {L : SSet.{u}} (g : ∀ i, (fibre π i : SSet.{u}) ⟶ L) :
    ∃ G : A ⟶ L, ∀ i, (fibre π i).ι ≫ G = g i := by
  have key : ∀ {n : SimplexCategoryᵒᵖ} (x : A.obj n) (i : I) (h : π.app n x = i),
      (g (π.app n x)).app n ⟨x, rfl⟩ = (g i).app n ⟨x, h⟩ := by
    intro n x i h
    subst h
    rfl
  refine ⟨{ app := fun n => ↾fun x => (g (π.app n x)).app n ⟨x, rfl⟩
            naturality := fun n m f => ?_ }, fun i => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (key (A.map f x) _ (HigherCat.discrete_app_map π f x)).trans
      (NatTrans.naturality_apply (g (π.app n x)) f ⟨x, rfl⟩)
  · ext n x
    exact key x.1 i x.2

/-- Two maps are equal when they agree on every fibre. -/
theorem hom_ext {L : SSet.{u}} {a b : A ⟶ L}
    (h : ∀ i, (fibre π i).ι ≫ a = (fibre π i).ι ≫ b) : a = b := by
  ext n x
  exact congrArg (fun φ : (fibre π (π.app n x) : SSet.{u}) ⟶ L => φ.app n ⟨x, rfl⟩)
    (h (π.app n x))

/-- Two maps into a Kan complex that are homotopic on every fibre are homotopic. -/
theorem nonempty_homotopy_of_fibres {L : SSet.{u}} {a b : A ⟶ L}
    (h : ∀ i, Nonempty (Homotopy ((fibre π i).ι ≫ a) ((fibre π i).ι ≫ b))) :
    Nonempty (Homotopy a b) := by
  have H := fun i => (h i).some
  let π' : A ⊗ Δ[1] ⟶ HigherCat.discrete.obj I := fst _ _ ≫ π
  let r (i : I) : (fibre π' i : SSet.{u}) ⟶ (fibre π i : SSet.{u}) ⊗ Δ[1] :=
    lift (Subfunctor.lift ((fibre π' i).ι ≫ fst _ _) (by
      rintro n _ ⟨x, rfl⟩
      exact x.2)) ((fibre π' i).ι ≫ snd _ _)
  obtain ⟨G, hG⟩ := exists_glue π' fun i => r i ≫ (H i).h
  have hend : ∀ (t : A ⟶ A ⊗ Δ[1]) (t' : ∀ i, (fibre π i : SSet.{u}) ⟶ fibre π i ⊗ Δ[1])
      (c : A ⟶ L), t ≫ fst _ _ = 𝟙 _ →
      (∀ i, t' i ≫ ((fibre π i).ι ▷ Δ[1]) = (fibre π i).ι ≫ t) →
      (∀ i, t' i ≫ (H i).h = (fibre π i).ι ≫ c) → t ≫ G = c := by
    intro t t' c ht ht' hc
    refine hom_ext π fun i => ?_
    rw [← Category.assoc]
    let s : (fibre π i : SSet.{u}) ⟶ (fibre π' i : SSet.{u}) :=
      Subfunctor.lift ((fibre π i).ι ≫ t) (by
        rintro n _ ⟨x, rfl⟩
        change π.app n ((t ≫ fst _ _).app n x.1) = i
        rw [ht]
        exact x.2)
    have hs : s ≫ (fibre π' i).ι = (fibre π i).ι ≫ t := rfl
    have hr : s ≫ r i = t' i := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [← cancel_mono (fibre π i).ι]
        simp only [Category.assoc]
        have e := congrArg (· ≫ fst _ _) (ht' i)
        simp only [Category.assoc, whiskerRight_fst] at e
        rw [e]
        exact rfl
      · have e := congrArg (· ≫ snd _ _) (ht' i)
        simp only [Category.assoc, whiskerRight_snd] at e
        rw [e]
        exact rfl
    rw [← hs, Category.assoc, hG, reassoc_of% hr]
    exact hc i
  refine ⟨RelativeMorphism.Homotopy.mk G
    (hend ι₀ (fun _ => ι₀) a (ι₀_fst _) (fun _ => ι₀_comp _) (fun i => (H i).h₀))
    (hend ι₁ (fun _ => ι₁) b (ι₁_fst _) (fun _ => ι₁_comp _) (fun i => (H i).h₁))
    (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩

end DiscreteBase

end SSet
