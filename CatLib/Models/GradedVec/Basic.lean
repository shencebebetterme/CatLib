/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finite-dimensional graded vector spaces

A graded space is a family of vector spaces. Its total dimension is finite precisely
when each piece is finite-dimensional and only finitely many pieces are nonzero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace CatLib

variable (k G : Type u) [Field k]

/-- The degrees in which a family of vector spaces has a nonzero component. -/
def GradedVec.support (X : Discrete G ⥤ ModuleCat.{u} k) : Set G :=
  {g | Nontrivial (X.obj ⟨g⟩)}

/-- The finite-dimensionality condition on the entire graded vector space. -/
def GradedVec.IsFinite : ObjectProperty (Discrete G ⥤ ModuleCat.{u} k) :=
  fun X ↦ (GradedVec.support k G X).Finite ∧ ∀ g : G, Module.Finite k (X.obj ⟨g⟩)

/-- Finite-dimensional `G`-graded vector spaces over `k`, with degree-preserving linear maps. -/
abbrev GradedVec := (GradedVec.IsFinite k G).FullSubcategory

namespace GradedVec

/-- Each homogeneous component of a finite-dimensional graded space is finite-dimensional. -/
instance finite_component (V : GradedVec k G) (g : G) : Module.Finite k (V.obj.obj ⟨g⟩) :=
  V.property.2 g

instance : (IsFinite k G).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    have inj (g : G) := (ModuleCat.mono_iff_injective (f.app ⟨g⟩)).1
      (((evaluation _ _).obj (Discrete.mk g)).map_mono f)
    refine ⟨hY.1.subset (fun g hg ↦ ?_), fun g ↦ ?_⟩
    · have : Nontrivial (X.obj ⟨g⟩) := hg
      exact (inj g).nontrivial
    · have := hY.2 g
      exact FiniteDimensional.of_injective (f.app ⟨g⟩).hom (inj g)

instance : (IsFinite k G).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    have surj (g : G) := (ModuleCat.epi_iff_surjective (f.app ⟨g⟩)).1
      (((evaluation _ _).obj (Discrete.mk g)).map_epi f)
    refine ⟨hX.1.subset (fun g hg ↦ ?_), fun g ↦ ?_⟩
    · have : Nontrivial (Y.obj ⟨g⟩) := hg
      exact (surj g).nontrivial
    · have := hX.2 g
      exact Module.Finite.of_surjective (f.app ⟨g⟩).hom (surj g)

instance : (IsFinite k G).ContainsZero where
  exists_zero := by
    let Z : Discrete G ⥤ ModuleCat.{u} k := 0
    have zeroPiece (g : G) : Subsingleton (Z.obj ⟨g⟩) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (((evaluation _ _).obj (Discrete.mk g)).map_isZero (isZero_zero _))
    refine ⟨Z, isZero_zero _, Set.finite_empty.subset ?_, fun g ↦ ?_⟩
    · intro g hg
      exact False.elim (not_nontrivial_iff_subsingleton.mpr (zeroPiece g) hg)
    · have := zeroPiece g
      infer_instance

instance : (IsFinite k G).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    classical
    constructor
    rintro X ⟨p⟩
    let components (g : G) : X.obj ⟨g⟩ →ₗ[k] ((j : Discrete J) → (p.diag.obj j).obj ⟨g⟩) :=
      LinearMap.pi fun j ↦ ((p.π.app j).app ⟨g⟩).hom
    have inj (g : G) : Function.Injective (components g) :=
      Concrete.to_product_injective_of_isLimit _ (isLimitOfPreserves
        ((evaluation _ _).obj (Discrete.mk g)) p.isLimit)
    refine ⟨(Set.finite_iUnion fun j ↦ (p.prop_diag_obj j).1).subset ?_, fun g ↦ ?_⟩
    · intro g hg
      by_contra h
      have zeroPiece (j : Discrete J) : Subsingleton ((p.diag.obj j).obj ⟨g⟩) :=
        not_nontrivial_iff_subsingleton.mp fun hj ↦ h (Set.mem_iUnion.mpr ⟨j, hj⟩)
      have : Subsingleton (X.obj ⟨g⟩) := (inj g).subsingleton
      exact not_nontrivial_iff_subsingleton.mpr this hg
    · have finitePiece (j : Discrete J) := (p.prop_diag_obj j).2 g
      exact FiniteDimensional.of_injective (components g) (inj g)

/-- The inclusion preserves monomorphisms because the subcategory contains kernels. -/
instance : (IsFinite k G).ι.PreservesMonomorphisms :=
  (IsFinite k G).preservesMonomorphisms_ι_of_isNormalEpiCategory

/-- The inclusion preserves epimorphisms because the subcategory contains cokernels. -/
instance : (IsFinite k G).ι.PreservesEpimorphisms :=
  (IsFinite k G).preservesEpimorphisms_ι_of_isNormalMonoCategory

end GradedVec

end CatLib
