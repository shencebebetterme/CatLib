/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:27:12 +08:00
-/
module

public import CatLib.CategoryTheory.AdjunctionRetracts
public import Mathlib.CategoryTheory.Monad.Coequalizer
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-! # Testing functors on free objects

For an adjunction whose right adjoint reflects coequalizers, the
counit presents every object as a coequalizer of free objects.
This tests maps, essential surjectivity and natural isomorphisms.
-/

@[expose] public section
noncomputable section

namespace CatLib.MonadAlgebras
open CategoryTheory Limits
variable {C E : Type*} [Category* C] [Category* E] {T : Monad C}

section
variable {D : Type*} [Category* D] {J : C ⥤ D} {R : D ⥤ C}
    (a : J ⊣ R) [ReflectsColimitsOfShape WalkingParallelPair R]
/-- The counit coequalizer, allowing unrelated hom universes. -/
def counitPresentation (M : D) :
    IsColimit (Cofork.ofπ (a.counit.app M) (a.counit_naturality (a.counit.app M))) :=
  isColimitOfIsColimitCoforkMap R _ (Monad.beckCoequalizer ((Monad.comparison a).obj M))

include a

/-- A coequalizer-preserving functor is fully faithful if it induces
bijections on maps from free objects. -/
def fullyFaithfulOfFree (F : D ⥤ E) [PreservesColimitsOfShape WalkingParallelPair F]
    (h : ∀ (X : C) (N : D), Function.Bijective (F.map (X := J.obj X) (Y := N))) :
    F.FullyFaithful := by
  apply Classical.choice
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective F).mpr
  intro M N
  let q := a.counit.app M
  let hq := counitPresentation a M
  constructor
  · intro f g e
    apply Cofork.IsColimit.hom_ext hq
    change q ≫ f = q ≫ g
    apply (h (R.obj M) N).injective
    rw [F.map_comp, F.map_comp, e]
  · intro f
    obtain ⟨u, hu⟩ := (h (R.obj M) N).surjective (F.map q ≫ f)
    have compat : J.map (R.map q) ≫ u = a.counit.app (J.obj (R.obj M)) ≫ u := by
      apply (h (R.obj (J.obj (R.obj M))) N).injective
      rw [F.map_comp, F.map_comp, hu, ← Category.assoc, ← Category.assoc, ← F.map_comp,
        ← F.map_comp, show J.map (R.map q) ≫ q = _ from a.counit_naturality q]
      rfl
    obtain ⟨g, hg⟩ := Cofork.IsColimit.desc' hq u compat
    have : Epi (F.map q) := epi_of_isColimit_cofork
      (isColimitCoforkMapOfIsColimit F (a.counit_naturality q) hq)
    refine ⟨g, (cancel_epi (F.map q)).mp ?_⟩
    change q ≫ g = u at hg
    exact (F.map_comp q g).symm.trans ((congrArg F.map hg).trans hu)

/-- The components on free objects detect isomorphisms between functors
preserving coequalizers. -/
theorem isIso_app_of_free {F G : D ⥤ E}
    [PreservesColimitsOfShape WalkingParallelPair F] [PreservesColimitsOfShape WalkingParallelPair G]
    (α : F ⟶ G) (h : ∀ X : C, IsIso (α.app (J.obj X))) (M : D) :
    IsIso (α.app M) := by
  let K := parallelPair (J.map (R.map (a.counit.app M))) (a.counit.app (J.obj (R.obj M)))
  let : ∀ j, IsIso ((Functor.whiskerLeft K α).app j) := by
    rintro (_|_)
    · exact h (R.obj (J.obj (R.obj M)))
    · exact h (R.obj M)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft K α)
  exact isIso_app_coconePt_of_preservesColimit K α _
    (counitPresentation a M)

end

/-- A fully faithful functor preserving coequalizers hits all algebras as soon
as its essential image contains the free ones. -/
theorem essSurj_of_free (F : E ⥤ T.Algebra) [HasCoequalizers E] [F.Full] [F.Faithful]
    [PreservesColimitsOfShape WalkingParallelPair F]
    (h : ∀ X : C, F.essImage (T.free.obj X)) : F.EssSurj where
  mem_essImage M := by
    apply F.essImage.prop_of_isColimit (Monad.beckAlgebraCoequalizer M)
    rintro (_|_)
    · exact h (T.obj M.A)
    · exact h M.A

open AdjunctionRetracts

/-- The comparison with an Eilenberg–Moore category is an equivalence
when the presentations agree on free objects. -/
theorem equivalence_of_freeComparison [HasCoequalizers E] {J : C ⥤ E}
    (H : E ⥤ T.Algebra) [PreservesColimitsOfShape WalkingParallelPair H]
    (j : J ⊣ H ⋙ T.forget) [ReflectsColimitsOfShape WalkingParallelPair (H ⋙ T.forget)]
    [∀ X, IsIso (freeComparison H T.adj j X)] : H.IsEquivalence := by
  let ff := fullyFaithfulOfFree j H (fun X Y => bijective_map_of_freeComparison H T.adj j X Y)
  let := ff.full
  let := ff.faithful
  let := essSurj_of_free H fun X => ⟨_, ⟨(asIso (freeComparison H T.adj j X)).symm⟩⟩
  exact {}

end CatLib.MonadAlgebras
