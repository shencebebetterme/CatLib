/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:47:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-! # The subquotient image of an additive functor (EGNO 1.8.18–19)

The image is the full subcategory on the subquotients of the values. It is
abelian, and its inclusion is exact. Local finiteness descends along this
inclusion. If the source has a generator and the functor preserves epis,
the image is generated under finite sums and subquotients by a single object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped ZeroObject Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]

/-- Pull back the subobject in the first presentation along the quotient map
in the second. Epimorphisms are stable under pullback in an abelian category. -/
theorem IsSubquotientOf.trans [Abelian D] {X Y Z : D}
    (h : IsSubquotientOf X Y) (g : IsSubquotientOf Y Z) : IsSubquotientOf X Z := by
  obtain ⟨A, i, p, mi, ep⟩ := h
  obtain ⟨B, j, q, mj, eq⟩ := g
  exact ⟨pullback q i, pullback.fst q i ≫ j, pullback.snd q i ≫ p, inferInstance, inferInstance⟩

namespace subquotientImage
variable (F : C ⥤ D)
local notation "P" => subquotientImage F

/-- The object of the subquotient image represented by a value of the functor. -/
def obj (X : C) : (P).FullSubcategory := ⟨F.obj X, X, IsSubquotientOf.refl _⟩

instance : (P).IsClosedUnderQuotients where
  prop_of_epi f _ h := by
    obtain ⟨X, S, i, p, mi, ep⟩ := h
    exact ⟨X, S, i, p ≫ f, mi, inferInstance⟩

instance [Abelian D] : (P).IsClosedUnderSubobjects where
  prop_of_mono f _ h := by
    obtain ⟨X, hX⟩ := h
    exact ⟨X, IsSubquotientOf.trans ⟨_, f, 𝟙 _, inferInstance, inferInstance⟩ hX⟩

variable [Abelian C] [Abelian D] [F.Additive]

instance : (P).ContainsZero where
  exists_zero := ⟨F.obj 0, F.map_isZero (isZero_zero _), (obj F 0).property⟩

/-- Finite products of subquotient presentations are again presentations
because an additive functor preserves finite biproducts. -/
instance : (P).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    let := Fintype.ofFinite J
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨G, hG⟩
    let Y := G.obj ∘ Discrete.mk
    choose X S i p mi ep using fun j : J => (show ∃ X, IsSubquotientOf (Y j) (F.obj X)
      from hG ⟨j⟩)
    let e : limit G ≅ ⨁ Y := HasLimit.isoOfNatIso Discrete.natIsoFunctor ≪≫
      (biproduct.isoProduct Y).symm
    exact ⟨⨁ X, ⨁ S, biproduct.map i ≫ (F.mapBiproduct X).inv,
      biproduct.map p ≫ e.inv, inferInstance, inferInstance⟩

/-- Left exactness of the inclusion of the image. -/
instance : PreservesFiniteLimits (P).ι := by
  have := (P).preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

/-- Right exactness of the inclusion of the image. -/
instance : PreservesFiniteColimits (P).ι := by
  have := (P).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

variable (k : Type*) [Field k] [Linear k D] [LocallyFinite k D]

/-- The image in any locally finite target is a locally finite abelian category.
Neither exactness of the functor nor finiteness of its source is needed here. -/
instance : LocallyFinite k (P).FullSubcategory where
  hom_finite _ _ := FiniteDimensional.of_injective ((P).ι.mapLinearMap k) (P).ι.map_injective
  finite_length X := HasFiniteLength.of_faithful_exact k (P).ι X

/-- Subquotient presentations can be read in the ambient category or in the
image itself. The intermediate subobject already belongs to the image. -/
theorem isSubquotientOf_iff (X Y : (P).FullSubcategory) :
    IsSubquotientOf X Y ↔ IsSubquotientOf X.obj Y.obj := by
  constructor
  · rintro ⟨A, i, p, mi, ep⟩
    exact ⟨A.obj, (P).ι.map i, (P).ι.map p, inferInstance, inferInstance⟩
  · rintro ⟨A, i, p, mi, ep⟩
    let B : (P).FullSubcategory := ⟨A, (P).prop_of_mono i Y.property⟩
    let j : B ⟶ Y := (P).homMk i
    let q : B ⟶ X := (P).homMk p
    exact ⟨B, j, q, (P).ι.mono_of_mono_map (f := j) mi, (P).ι.epi_of_epi_map (f := q) ep⟩

end subquotientImage

/-- The generating condition of EGNO 1.8.17. Here generation is by
subquotients of finite direct sums, a priori weaker than being a separator. -/
def IsSubquotientGenerator [Abelian C] (G : C) : Prop :=
  ∀ X : C, ∃ n : ℕ, IsSubquotientOf X (⨁ fun _ : Fin n => G)

namespace subquotientImage
variable (k : Type*) [Field k] [Abelian C] [Abelian D] [Linear k C]
    (F : C ⥤ D) [F.Additive] [F.PreservesEpimorphisms]
local notation "P" => subquotientImage F

include k in
/-- A separator of the source generates the image by finite sums and
subquotients. Only preservation of epimorphisms is used beyond additivity. -/
theorem isSubquotientGenerator [LocallyFinite k C] {G : C} (sep : IsSeparator G) :
    IsSubquotientGenerator (obj F G) := by
  intro Y
  obtain ⟨X, hX⟩ := Y.property
  let n := Module.finrank k (G ⟶ X)
  let V (_ : Fin n) := G
  let W (_ : Fin n) := obj F G
  let a : (⨁ V) ⟶ X := biproduct.desc (Module.finBasis k (G ⟶ X))
  have : Epi a := FiniteRightAdjoint.epi_basisDesc k G X sep
  let e : (P).ι.obj (⨁ W) ≅ F.obj (⨁ V) :=
    (P).ι.mapBiproduct W ≪≫ (F.mapBiproduct V).symm
  refine ⟨n, (isSubquotientOf_iff F _ _).mpr (IsSubquotientOf.trans hX ?_)⟩
  exact ⟨_, 𝟙 _, e.hom ≫ F.map a, inferInstance, inferInstance⟩

include k in
/-- The direct step in EGNO 1.8.19. The object generating the image can be
taken to be the image of a projective generator of the source. -/
theorem exists_subquotientGenerator [FiniteAbelianCategory k C] :
    ∃ G : C, Projective G ∧ IsSeparator G ∧ IsSubquotientGenerator (obj F G) := by
  obtain ⟨G, proj, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  exact ⟨G, proj, sep, isSubquotientGenerator k F sep⟩

end subquotientImage
end CatLib
