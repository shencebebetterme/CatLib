/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:13:39 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Subquotients
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # Recognizing equivalences by lifting subobjects (EGNO 1.10.1)

The graph of a morphism between two images is a subobject of the image
of a biproduct. Lifting that graph proves fullness. Lifting kernels and
preserving cokernels puts every quotient of an image in the essential image,
so dominance suffices for essential surjectivity.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D)

/-- The comparison is over the ambient object `F.obj X`, not just an
abstract isomorphism between the two subobjects. -/
def LiftsSubobjects : Prop :=
  ∀ {Y : D} {X : C} (i : Y ⟶ F.obj X) [Mono i],
    ∃ (Z : C) (f : Z ⟶ X) (e : F.obj Z ≅ Y), e.hom ≫ i = F.map f

/-- The graph argument uses no exactness. Faithfulness reflects the
invertibility of the first projection from a lifted graph. -/
theorem full_of_liftsSubobjects [F.Additive] [F.Faithful] (lift : LiftsSubobjects F) :
    F.Full where
  map_surjective {X Y} u := by
    let i := biprod.lift (𝟙 (F.obj X)) u
    have : Mono i := mono_of_mono_fac (show i ≫ biprod.fst = 𝟙 _ by simp [i])
    obtain ⟨Z, f, e, h⟩ := lift (i ≫ (F.mapBiprod X Y).inv)
    have graph : F.map f ≫ (F.mapBiprod X Y).hom = e.hom ≫ i := by
      rw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have fst : F.map (f ≫ biprod.fst) = e.hom := by
      simpa [Functor.mapBiprod_hom, i] using congrArg (· ≫ biprod.fst) graph
    have snd : F.map (f ≫ biprod.snd) = e.hom ≫ u := by
      simpa [Functor.mapBiprod_hom, i] using congrArg (· ≫ biprod.snd) graph
    have : IsIso (F.map (f ≫ biprod.fst)) := by rw [fst]; infer_instance
    have := isIso_of_reflects_iso (f ≫ biprod.fst) F
    refine ⟨inv (f ≫ biprod.fst) ≫ f ≫ biprod.snd, ?_⟩
    rw [← fst] at snd
    rw [F.map_comp, F.map_inv, snd, IsIso.inv_hom_id_assoc]

/-- To realize a quotient, lift its kernel inclusion and apply the functor
to the cokernel of the lifted morphism. -/
theorem essImage_of_epi_of_liftsSubobjects [F.Additive] [PreservesFiniteColimits F]
    (lift : LiftsSubobjects F) {X : C} {Y : D} (p : F.obj X ⟶ Y) [Epi p] :
    F.essImage Y := by
  obtain ⟨K, f, e, hf⟩ := lift (kernel.ι p)
  let a : Arrow.mk (F.map f) ≅ Arrow.mk (kernel.ι p) :=
    Arrow.isoMk e (Iso.refl _) (by simpa using hf)
  have ex : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  exact ⟨cokernel f, ⟨CokernelCofork.mapIsoOfIsColimit
    (isColimitOfHasCokernelOfPreservesColimit F f) ex.gIsCokernel a⟩⟩

/-- In a dominant functor lifting subobjects and preserving cokernels,
every target object is isomorphic to an image. -/
theorem essSurj_of_dominant_of_liftsSubobjects [F.Additive] [PreservesFiniteColimits F]
    (dom : IsDominant F) (lift : LiftsSubobjects F) : F.EssSurj := by
  constructor
  intro Y
  obtain ⟨X, U, i, p, mi, ep⟩ := dom Y
  obtain ⟨Z, _, e, _⟩ := lift i
  exact essImage_of_epi_of_liftsSubobjects F lift (e.hom ≫ p)

/-- The equivalence criterion used in EGNO 1.10.1. The functor may be
merely right exact, and no local finiteness is required. -/
theorem isEquivalence_of_dominant_of_liftsSubobjects [F.Additive] [F.Faithful]
    [PreservesFiniteColimits F] (dom : IsDominant F) (lift : LiftsSubobjects F) :
    F.IsEquivalence where
  full := full_of_liftsSubobjects F lift
  essSurj := essSurj_of_dominant_of_liftsSubobjects F dom lift

end CatLib
