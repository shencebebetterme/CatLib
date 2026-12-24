/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:08:21 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableComparison
public import CatLib.CategoryTheory.SeparableTriangles
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction

/-! # Separable adjunctions on derived categories

Chen, *A note on separable functors and monads*, §4. An exact
adjunction induces one on unbounded derived categories. A natural
splitting descends through localization at quasi-isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.FunctorSeparation
open CategoryTheory Limits Pretriangulated
set_option backward.isDefEq.respectTransparency false

universe w w'
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- Apply the unit and counit in each degree. The triangle equations
are those of the original adjunction at each term. -/
def complexAdjunction {ι : Type*} (c : ComplexShape ι) :
    F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c where
  unit := adj.unit.mapHomologicalComplex c
  counit := adj.counit.mapHomologicalComplex c
  left_triangle_components X := by
    ext i
    exact adj.left_triangle_components (X.X i)
  right_triangle_components X := by
    ext i
    exact adj.right_triangle_components (X.X i)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

/-- The derived adjunction obtained by localizing the degreewise one
at quasi-isomorphisms on both sides. -/
def derivedAdjunction : F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (complexAdjunction adj (.up ℤ)).localization DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso D (.up ℤ)) _ _

/-- The derived image of a split pair of natural transformations
between exact endofunctors is again split. -/
theorem derived_retract {H : D ⥤ D} [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] (i : 𝟭 D ⟶ H) (p : H ⟶ 𝟭 D) (e : i ≫ p = 𝟙 _) :
    i.mapDerivedCategory ≫ p.mapDerivedCategory = 𝟙 _ := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso D (.up ℤ))
  intro X
  have r : (i.mapHomologicalComplex (.up ℤ)).app X ≫
      (p.mapHomologicalComplex (.up ℤ)).app X = 𝟙 _ := by
    ext n
    exact NatTrans.congr_app e (X.X n)
  simp only [NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc, r,
    DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app, NatTrans.id_app, CategoryTheory.Functor.comp_obj]

/-- The derived right adjoint is separable. Transport the retract
`𝟭 D ⟶ G ⋙ F ⟶ 𝟭 D` along the identity and composition comparisons. -/
def derived (s : FunctorSeparation G) : FunctorSeparation G.mapDerivedCategory := by
  let u := CategoryTheory.Functor.mapDerivedCategoryIdIso D
  let v := CategoryTheory.Functor.mapDerivedCategoryCompIso G F
  let i := s.sectionOfRight adj
  refine ofRetract (u.inv ≫ i.mapDerivedCategory ≫ v.inv)
    (v.hom ≫ adj.counit.mapDerivedCategory ≫ u.hom) ?_
  have h := derived_retract i adj.counit (s.section_counit adj)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc i.mapDerivedCategory,
    h, Category.id_comp, Iso.inv_hom_id]

/-- The derived monad is separable and the comparison is an equivalence
on Karoubi envelopes, without any idempotent completeness hypothesis. -/
theorem derived_comparison (s : FunctorSeparation G) :
    Nonempty (MonadSeparation (derivedAdjunction adj).toMonad) ∧
      (karoubiMap (Monad.comparison (derivedAdjunction adj))).IsEquivalence :=
  (iff_comparison (derivedAdjunction adj)).mp ⟨s.derived adj⟩

/-- Chen, Remark 4.2, for exact adjunctions. Only the derived category
on the side of the right adjoint's domain needs to split idempotents. -/
theorem derived_monadic (s : FunctorSeparation G)
    [IsIdempotentComplete (DerivedCategory D)] :
    (Monad.comparison (derivedAdjunction adj)).IsEquivalence :=
  ((iff_monadic (derivedAdjunction adj)).mp ⟨s.derived adj⟩).2

include adj in
/-- Distinguished triangles can be tested after applying the derived
right adjoint. This holds before any idempotent completion. -/
theorem derived_distinguished_iff (s : FunctorSeparation G)
    (T : Triangle (DerivedCategory D)) :
    G.mapDerivedCategory.mapTriangle.obj T ∈ distTriang (DerivedCategory C) ↔
      T ∈ distTriang (DerivedCategory D) :=
  (s.derived adj).map_distinguished_iff T

end CatLib.FunctorSeparation
