/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:54:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import CatLib.CategoryTheory.Abelian.SocleExistence
public import CatLib.TensorCategory.FiniteTensor

/-! # Simple socles of indecomposable projectives (EGNO Remark 6.1.5)

In any finite-length abelian setting, two distinct simple subobjects of an
injective object would give an endomorphism that is zero on one and the identity
on the other. Fitting's lemma excludes this for indecomposable objects.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] {P : C}

namespace HasFiniteLength

/-- Every simple subobject of a finite-length indecomposable injective lies in
every other one. -/
theorem simple_subobject_le [Injective P] (finite : HasFiniteLength P) (ind : Indecomposable P)
    (S T : Subobject P) (hs : Simple (S : C)) (ht : Simple (T : C)) : S ≤ T := by
  by_cases h : S.arrow ≫ cokernel.π T.arrow = 0
  · exact Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow h)
      (Abelian.monoLift_comp T.arrow S.arrow h)
  have := mono_of_nonzero_from_simple h
  let f := Injective.factorThru S.arrow (S.arrow ≫ cokernel.π T.arrow)
  let a := End.of (cokernel.π T.arrow ≫ f)
  have ha : T.arrow ≫ a.asHom = 0 := by
    change T.arrow ≫ cokernel.π T.arrow ≫ f = 0
    rw [← Category.assoc, cokernel.condition, zero_comp]
  have hb : S.arrow ≫ (1 - a).asHom = 0 := by
    change S.arrow ≫ (𝟙 P - (cokernel.π T.arrow ≫ f)) = 0
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, Injective.comp_factorThru, sub_self]
  exfalso
  rcases finite.isUnit_or_isNilpotent ind a with u | n
  · have := (isUnit_iff_isIso a).mp u
    exact Simple.not_isZero (T : C) (IsZero.of_mono_eq_zero _ ha)
  · have := (isUnit_iff_isIso (1 - a)).mp n.isUnit_one_sub
    exact Simple.not_isZero (S : C) (IsZero.of_mono_eq_zero _ hb)

/-- A finite-length indecomposable injective has a unique simple subobject. -/
theorem existsUnique_simple_subobject [Injective P] (finite : HasFiniteLength P)
    (ind : Indecomposable P) : ∃! S : Subobject P, Simple (S : C) := by
  obtain ⟨A, hA, i, mi⟩ := finite.exists_simple_mono ind.1
  have hs : Simple (Subobject.mk i : C) := Simple.of_iso (Subobject.underlyingIso i)
  exact ⟨Subobject.mk i, hs, fun T ht => le_antisymm
    (finite.simple_subobject_le ind T _ ht hs) (finite.simple_subobject_le ind _ T hs ht)⟩

/-- The unique simple subobject is the socle, characterized by its universal property. -/
theorem simple_socle_of_injective [Injective P] (finite : HasFiniteLength P)
    (ind : Indecomposable P) : ∃ S : Subobject P, IsSocle S ∧ Simple (S : C) := by
  obtain ⟨S, hs, unique⟩ := finite.existsUnique_simple_subobject ind
  exact ⟨S, ⟨fun T ht => (unique T ht).le, fun _ h => h hs⟩, hs⟩

end HasFiniteLength

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]

/-- EGNO 6.1.5. An indecomposable projective of finite length has simple socle. -/
theorem simple_socle_of_projective [Projective P] (finite : HasFiniteLength P)
    (ind : Indecomposable P) : ∃ S : Subobject P, IsSocle S ∧ Simple (S : C) := by
  have := injective_of_projective P
  exact finite.simple_socle_of_injective ind

/-- EGNO 6.1.5, uniqueness of the simple subobject. -/
theorem existsUnique_simple_subobject_of_projective [Projective P] (finite : HasFiniteLength P)
    (ind : Indecomposable P) : ∃! S : Subobject P, Simple (S : C) := by
  have := injective_of_projective P
  exact finite.existsUnique_simple_subobject ind

end CatLib
