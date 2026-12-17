/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:31:10 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Realization
public import CatLib.CategoryTheory.Linear.ChosenInverse

/-! # Recognizing homogeneous pieces of a realization

Given a realization `J : H ⥤ C`, its lift to the tagged components is
fully faithful. Every homogeneous object comes from a single object of
`H` with exactly the required degree, even for the zero objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomogeneousSystem
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {H C : Type (u+1)} [Category.{u} H] [Category.{u} C] [Preadditive H] [Linear k H]
  [MonoidalCategory H] [MonoidalPreadditive H] [MonoidalLinear k H]
  [FusionCategory k C] [Fintype (SimpleClass C)]
  {S : HomogeneousSystem k G H} {γ : FusionGrading k C G} (r : S.Realization γ)

/-- The singleton inclusions are the canonical realization in the total category. -/
def canonical (S : HomogeneousSystem k G H) : S.Realization S.grading where
  toTensorGenerators := S.singletons
  preserves := S.component

namespace Realization

/-- The comparison to tagged objects, carrying the prescribed degree on the nose. -/
def tags : H ⥤ γ.Homogeneous where
  obj X := ⟨S.degree X,r.functor.obj X,r.preserves X⟩
  map f := InducedCategory.homMk (r.functor.map f)
  map_id _ := InducedCategory.hom_ext (r.functor.map_id _)
  map_comp f g := InducedCategory.hom_ext (r.functor.map_comp f g)

instance : r.tags.Additive where
  map_add := InducedCategory.hom_ext r.functor.map_add
instance : r.tags.Linear k where
  map_smul f c := InducedCategory.hom_ext (r.functor.map_smul c f)

instance : r.tags.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := InducedCategory.isoMk (Functor.Monoidal.εIso r.functor)
    μIso := fun X Y => InducedCategory.isoMk (Functor.Monoidal.μIso r.functor X Y)
    μIso_hom_natural_left := fun f Y => InducedCategory.hom_ext (μ_natural_left r.functor f Y)
    μIso_hom_natural_right := fun X f => InducedCategory.hom_ext (μ_natural_right r.functor X f)
    associativity := fun X Y Z => InducedCategory.hom_ext (associativity r.functor X Y Z)
    left_unitality := fun X => InducedCategory.hom_ext (left_unitality r.functor X)
    right_unitality := fun X => InducedCategory.hom_ext (right_unitality r.functor X) }

/-- All maps of the image are already present before taking direct sums. -/
def tagsFullyFaithful : r.tags.FullyFaithful where
  preimage f := r.ff.preimage f.hom
  map_preimage f := InducedCategory.hom_ext (r.ff.map_preimage f.hom)
  preimage_map f := r.ff.preimage_map f

/-- The given realization is essentially surjective separately on each fiber. -/
theorem exists_preimage (Y : γ.Homogeneous) :
    ∃ X, S.degree X = Y.degree ∧ Nonempty (r.tags.obj X ≅ Y) := by
  let e := r.extend.equiv
  have h : S.grading.component k S.Total Y.degree (e.inverse.obj Y.obj) :=
    (r.extend.component_iff _ _).mp ((γ.component k C _).prop_of_iso
      (e.counitIso.app Y.obj).symm Y.member)
  obtain ⟨X,hx,⟨i⟩⟩ := S.exists_singleton _ h
  exact ⟨X,hx,⟨InducedCategory.isoMk ((r.restriction.app X).symm ≪≫
    e.functor.mapIso i ≪≫ e.counitIso.app Y.obj)⟩⟩

/-- Equivalence with all tagged objects. Its inverse uses a preimage
in the indicated fiber, including when the object is zero. -/
abbrev tagEquivalence : H ≌ γ.Homogeneous :=
  equivalenceOfLifts r.tags r.tagsFullyFaithful (fun Y => (r.exists_preimage Y).choose)
    (fun Y => (r.exists_preimage Y).choose_spec.2.some)

@[simp] theorem tagEquivalence_degree (X : H) :
    (r.tagEquivalence.functor.obj X).degree = S.degree X := rfl

@[simp] theorem tagEquivalence_inverse_degree (Y : γ.Homogeneous) :
    S.degree (r.tagEquivalence.inverse.obj Y) = Y.degree :=
  (r.exists_preimage Y).choose_spec.1

/-- Forgetting the tags gives back the original strong monoidal functor. -/
def forgetTags : r.tagEquivalence.functor ⋙ γ.homogeneousInclusion ≅ r.functor := Iso.refl _

instance : r.forgetTags.hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ ε r.functor) ≫ 𝟙 _ = ε r.functor
    simp
  tensor X Y := by
    change (𝟙 _ ≫ μ r.functor X Y) ≫ 𝟙 _ =
      (𝟙 (r.functor.obj X) ⊗ₘ 𝟙 (r.functor.obj Y)) ≫ μ r.functor X Y
    simp

end Realization
end CatLib.HomogeneousSystem
