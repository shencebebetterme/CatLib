/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Anodyne
public import CatLib.HigherCategory.WeakEquivalence.Laws
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.SmallObject.Basic

@[expose] public section
/-! # Functorial Kan replacement of simplicial sets -/

universe u

open CategoryTheory Limits HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace HigherCat

/-- There is a functor `R` on simplicial sets with a natural anodyne extension `X ⟶ R X` into
a Kan complex: the functorial factorisation of the maps `X ⟶ *` given by the small object
argument for the horn inclusions. -/
theorem exists_functor_anodyneExtensions_kanComplex :
    ∃ (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 SSet.{u} ⟶ R),
      (∀ X, SSet.KanComplex (R.obj X)) ∧ ∀ X, SSet.anodyneExtensions (η.app X) := by
  let data := MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp
  let F : SSet.{u} ⥤ Arrow SSet.{u} :=
    { obj := fun X => Arrow.mk (terminal.from X)
      map := fun f => Arrow.homMk f (𝟙 _) }
  refine ⟨F ⋙ data.Z, Functor.whiskerLeft F data.i, fun X => ?_, fun X => data.hi (F.obj X)⟩
  have h := data.hp (F.obj X)
  rw [terminal.hom_ext (data.p.app (F.obj X)) (terminal.from _)] at h
  exact (HomotopicalAlgebra.fibration_iff _).2 h

/-- There is a functor `R` on simplicial sets with a natural weak homotopy equivalence
`X ⟶ R X` into a Kan complex. -/
theorem exists_functor_isWeakEquivalence_kanComplex :
    ∃ (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 SSet.{u} ⟶ R),
      (∀ X, SSet.KanComplex (R.obj X)) ∧ ∀ X, IsWeakEquivalence (η.app X) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  exact ⟨R, η, hR, fun X W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions (hη X) W⟩

/-- An anodyne extension is a weak homotopy equivalence. -/
theorem IsWeakEquivalence.of_anodyneExtensions {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.anodyneExtensions f) : IsWeakEquivalence f :=
  fun W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions hf W

end HigherCat
