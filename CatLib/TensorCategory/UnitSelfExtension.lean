/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:12:45 +08:00
-/
module

public import CatLib.TensorCategory.UnitExtensionPowers
public import CatLib.CategoryTheory.Abelian.UnitExtensions

/-! # The unit has no nonsplit self-extension in characteristic zero (EGNO 4.4.1)

The tensor-power calculation tests the action of one endomorphism of the
projective cover. It must be nilpotent by finite length, yet its n-th power
acts nontrivially on maps into the n-th tensor power for every n.
-/

@[expose] public section
namespace CatLib.UnitExtension
open CategoryTheory Limits MonoidalCategory
universe u v w

variable (k : Type*) [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [Simple (𝟙_ C)]

include k in
/-- A projective cover of the simple unit suffices, even if other objects
are not known to have projective covers. -/
theorem split_of_cover {P : C} {p : P ⟶ 𝟙_ C} (hp : IsProjectiveCover p)
    {V : C} (i : 𝟙_ C ⟶ V) (q : V ⟶ 𝟙_ C) (w : i ≫ q = 0)
    (h : (ShortComplex.mk i q w).ShortExact) : IsSplitEpi q := by
  by_contra ns
  have := hp.projective
  have := hp.epi
  obtain ⟨a, v, hv, ha, kill, nil⟩ := hp.exists_nilpotent_lift k i q w h ns
  exact not_nilpotent k h hv ha kill nil

variable [FiniteAbelianCategory k C]

include k in
/-- EGNO 4.4.1, in terms of short exact sequences. -/
theorem split {V : C} (i : 𝟙_ C ⟶ V) (q : V ⟶ 𝟙_ C) (w : i ≫ q = 0)
    (h : (ShortComplex.mk i q w).ShortExact) : IsSplitEpi q := by
  obtain ⟨P, p, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) (𝟙_ C)
  exact split_of_cover k hp i q w h

include k in
/-- The derived-category Ext group vanishes in any universe in which it is formed. -/
theorem subsingleton_ext_one [HasExt.{w} C] :
    Subsingleton (Abelian.Ext.{w} (𝟙_ C) (𝟙_ C) 1) :=
  subsingleton_ext_one_of_split _ _ (fun i q w h => split k i q w h)

include k in
/-- EGNO 4.4.1, with no additional smallness hypothesis. -/
theorem ext_one_eq_zero :
    letI := HasExt.standard C
    ∀ e : Abelian.Ext.{max u v} (𝟙_ C) (𝟙_ C) 1, e = 0 := by
  let := HasExt.standard C
  have := subsingleton_ext_one k (C := C)
  exact fun _ => Subsingleton.elim _ _

end CatLib.UnitExtension
