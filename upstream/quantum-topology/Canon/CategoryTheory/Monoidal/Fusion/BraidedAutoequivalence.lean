/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.FullyDualizable
public import Canon.CategoryTheory.Bicategory.Monoidal.Basic
public import Canon.CategoryTheory.InfinityTwo.Basic
public import Canon.CategoryTheory.Linear.Semisimple
public import Canon.CategoryTheory.Monoidal.Action.Linear
public import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
public import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.RingQuot
public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Quotient.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.ULift
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section
universe v u v₂ u₂ v₃ u₃ v₄ u₄ w

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Limits

section BraidedEquivalence

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C]

namespace LaxMonoidalFunctor

variable (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- A *braided equivalence* of `k`-linear braided monoidal categories: a monoidal functor that is
`k`-linear, an equivalence of categories, and compatible with the braidings,
`μ_{X,Y} ≫ F c_{X,Y} = c_{FX,FY} ≫ μ_{Y,X}`.  It is a property of the functor with its monoidal
structure (Definition 8.1.7 and Remark 8.1.8), for any pair of such categories.  Between braided
fusion categories these are the 1-morphisms of `MonoidalCategory.BraidedEquivalenceBicategory`.
Over a field it agrees with `TensorCat.IsBraidedEquivalence`, which is stated for a functor with a
braided structure; here the functors are bundled, so that the equivalences form a full subcategory.

See more: egno-tensor-categories p.213
See more: egno-tensor-categories p.83
See more: muger-subfactors-categories-i p.6
Convention: braided equivalences are the 1-morphisms of the 2-groupoid, here between any `k`-linear braided monoidal categories; they are taken `k`-linear, as tensor functors are (EGNO 4.2.5), automatic for `k = ℕ` with finite biproducts; monoidal functors are lax monoidal ones whose `ε` and `μ` are isomorphisms; Definition 8.1.7 has no linear structure. -/
def isBraidedEquivalence [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] :
    ObjectProperty (LaxMonoidalFunctor C D) := fun F =>
  (IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y)) ∧
    (∃ _ : F.toFunctor.Additive, F.toFunctor.Linear k) ∧ F.toFunctor.IsEquivalence ∧
    ∀ X Y : C, μ F.toFunctor X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F.toFunctor Y X

variable {k C D} [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

variable (k C) in
/-- The identity is a braided equivalence. -/
theorem isBraidedEquivalence_id :
    isBraidedEquivalence k C C (LaxMonoidalFunctor.of (𝟭 C)) := by
  refine ⟨⟨?_, fun X Y => ?_⟩, ⟨inferInstanceAs (𝟭 C).Additive,
    inferInstanceAs ((𝟭 C).Linear k)⟩, inferInstanceAs (𝟭 C).IsEquivalence, fun X Y => ?_⟩
  · exact inferInstanceAs (IsIso (ε (𝟭 C)))
  · exact inferInstanceAs (IsIso (μ (𝟭 C) X Y))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Braided equivalences compose. -/
theorem isBraidedEquivalence_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [BraidedCategory E] [Preadditive E] [Linear k E] {F : LaxMonoidalFunctor C D}
    {G : LaxMonoidalFunctor D E} (hF : isBraidedEquivalence k C D F)
    (hG : isBraidedEquivalence k D E G) :
    isBraidedEquivalence k C E (LaxMonoidalFunctor.of (F.toFunctor ⋙ G.toFunctor)) := by
  obtain ⟨⟨hεF, hμF⟩, ⟨_, _⟩, _, hβF⟩ := hF
  obtain ⟨⟨hεG, hμG⟩, ⟨_, _⟩, _, hβG⟩ := hG
  refine ⟨⟨?_, fun X Y => ?_⟩, ⟨?_, ?_⟩, ?_, fun X Y => ?_⟩
  · change IsIso (ε (F.toFunctor ⋙ G.toFunctor))
    rw [Functor.LaxMonoidal.comp_ε]
    infer_instance
  · have := hμG (F.obj X) (F.obj Y)
    have := hμF X Y
    change IsIso (μ (F.toFunctor ⋙ G.toFunctor) X Y)
    rw [Functor.LaxMonoidal.comp_μ]
    infer_instance
  · exact inferInstanceAs (F.toFunctor ⋙ G.toFunctor).Additive
  · exact inferInstanceAs ((F.toFunctor ⋙ G.toFunctor).Linear k)
  · exact inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence
  · change (μ G.toFunctor _ _ ≫ G.map (μ F.toFunctor X Y)) ≫ G.map (F.map (β_ X Y).hom) =
      (β_ _ _).hom ≫ μ G.toFunctor _ _ ≫ G.map (μ F.toFunctor Y X)
    rw [Category.assoc, ← G.toFunctor.map_comp, hβF X Y, G.toFunctor.map_comp, ← Category.assoc,
      hβG, Category.assoc]

end LaxMonoidalFunctor

namespace MonoidalCategory

variable (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

abbrev BraidedEquivalenceGroupoid : Type (max u v u₂ v₂) :=
  Core (LaxMonoidalFunctor.isBraidedEquivalence k C D).FullSubcategory

namespace BraidedEquivalenceGroupoid

def id : BraidedEquivalenceGroupoid k C C :=
  ⟨⟨LaxMonoidalFunctor.of (𝟭 C), LaxMonoidalFunctor.isBraidedEquivalence_id k C⟩⟩

variable {k C D} (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  [Preadditive E] [Linear k E]

def comp (F : BraidedEquivalenceGroupoid k C D) (G : BraidedEquivalenceGroupoid k D E) :
    BraidedEquivalenceGroupoid k C E :=
  ⟨⟨LaxMonoidalFunctor.of (F.of.obj.toFunctor ⋙ G.of.obj.toFunctor),
    LaxMonoidalFunctor.isBraidedEquivalence_comp F.of.property G.of.property⟩⟩

variable {E} {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E'] [BraidedCategory E']
  [Preadditive E'] [Linear k E']

def isoMk {F G : BraidedEquivalenceGroupoid k C D} (e : F.of.obj.toFunctor ≅ G.of.obj.toFunctor)
    (he : NatTrans.IsMonoidal e.hom := by infer_instance) : F ≅ G :=
  Core.isoMk (ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoMk e))

abbrev natTrans {F G : BraidedEquivalenceGroupoid k C D} (η : F ⟶ G) :
    F.of.obj.toFunctor ⟶ G.of.obj.toFunctor :=
  η.iso.hom.hom.hom

@[ext]
lemma hom_ext {F G : BraidedEquivalenceGroupoid k C D} {η θ : F ⟶ G}
    (h : ∀ X, (natTrans η).app X = (natTrans θ).app X) : η = θ :=
  Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext h))))

noncomputable def homMk {F G : BraidedEquivalenceGroupoid k C D}
    (τ : F.of.obj.toFunctor ⟶ G.of.obj.toFunctor) (hτ : NatTrans.IsMonoidal τ := by infer_instance)
    (hi : IsIso τ := by infer_instance) : F ⟶ G :=
  ⟨ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ (asIso τ) ‹_›)⟩

instance {F G : BraidedEquivalenceGroupoid k C D} (η : F ⟶ G) : IsIso (natTrans η) :=
  ⟨η.iso.inv.hom.hom, congrArg (fun f => f.hom.hom) η.iso.hom_inv_id,
    congrArg (fun f => f.hom.hom) η.iso.inv_hom_id⟩

noncomputable def whiskerLeft (F : BraidedEquivalenceGroupoid k C D)
    {G H : BraidedEquivalenceGroupoid k D E} (η : G ⟶ H) : comp E F G ⟶ comp E F H :=
  homMk (Functor.whiskerLeft F.of.obj.toFunctor (natTrans η)) (inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft F.of.obj.toFunctor (natTrans η) :
      F.of.obj.toFunctor ⋙ G.of.obj.toFunctor ⟶ F.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))
    (inferInstanceAs (IsIso (Functor.whiskerLeft F.of.obj.toFunctor (natTrans η) :
      F.of.obj.toFunctor ⋙ G.of.obj.toFunctor ⟶ F.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))

noncomputable def whiskerRight {F G : BraidedEquivalenceGroupoid k C D} (η : F ⟶ G)
    (H : BraidedEquivalenceGroupoid k D E) : comp E F H ⟶ comp E G H :=
  homMk (Functor.whiskerRight (natTrans η) H.of.obj.toFunctor) (inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerRight (natTrans η) H.of.obj.toFunctor :
      F.of.obj.toFunctor ⋙ H.of.obj.toFunctor ⟶ G.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))
    (inferInstanceAs (IsIso (Functor.whiskerRight (natTrans η) H.of.obj.toFunctor :
      F.of.obj.toFunctor ⋙ H.of.obj.toFunctor ⟶ G.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))

def associator (F : BraidedEquivalenceGroupoid k C D) (G : BraidedEquivalenceGroupoid k D E)
    (H : BraidedEquivalenceGroupoid k E E') : comp E' (comp E F G) H ≅ comp E' F (comp E' G H) :=
  isoMk (Functor.associator F.of.obj.toFunctor G.of.obj.toFunctor H.of.obj.toFunctor)
    (inferInstanceAs (NatTrans.IsMonoidal
      (Functor.associator F.of.obj.toFunctor G.of.obj.toFunctor H.of.obj.toFunctor).hom))

def leftUnitor (F : BraidedEquivalenceGroupoid k C D) : comp D (id k C) F ≅ F :=
  isoMk F.of.obj.toFunctor.leftUnitor
    (inferInstanceAs (NatTrans.IsMonoidal F.of.obj.toFunctor.leftUnitor.hom))

def rightUnitor (F : BraidedEquivalenceGroupoid k C D) : comp D F (id k D) ≅ F :=
  isoMk F.of.obj.toFunctor.rightUnitor
    (inferInstanceAs (NatTrans.IsMonoidal F.of.obj.toFunctor.rightUnitor.hom))

end BraidedEquivalenceGroupoid

end MonoidalCategory

end BraidedEquivalence

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

end CategoryTheory
