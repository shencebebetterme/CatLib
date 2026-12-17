/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:28:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SerreSubcategory
public import CatLib.CategoryTheory.Abelian.SubquotientImage

/-! # Serre classes specified by simple subquotients

In a short exact sequence, a simple subquotient of the middle term is a
subquotient of one of the ends. This works in an arbitrary abelian category
without finiteness or linearity hypotheses.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M]

/-- A simple subquotient of an extension already occurs at one end.
Restrict its quotient map to the kernel of the projection to the right.
If the restriction vanishes, the map descends to the image on the right. -/
theorem IsSubquotientOf.simple_of_shortExact {X : M} [Simple X] {T : ShortComplex M}
    (sub : IsSubquotientOf X T.X₂) (h : T.ShortExact) :
    IsSubquotientOf X T.X₁ ∨ IsSubquotientOf X T.X₃ := by
  obtain ⟨U, i, p, mi, ep⟩ := sub
  let q := factorThruImage (i ≫ T.g)
  by_cases z : kernel.ι q ≫ p = 0
  · exact Or.inr ⟨_, image.ι (i ≫ T.g), Abelian.epiDesc q p z, inferInstance,
      epi_of_epi_fac (Abelian.comp_epiDesc q p z)⟩
  · have w : (kernel.ι q ≫ i) ≫ T.g = 0 := by
      rw [Category.assoc]
      refine (congrArg (kernel.ι q ≫ ·) (image.fac (i ≫ T.g)).symm).trans ?_
      rw [← Category.assoc, kernel.condition, zero_comp]
    have := h.mono_f
    obtain ⟨m, hm⟩ := h.exact.lift' (kernel.ι q ≫ i) w
    exact Or.inl ⟨_, m, kernel.ι q ≫ p, mono_of_mono_fac hm, epi_of_nonzero_to_simple z⟩

/-- Objects all of whose simple subquotients have labels in S. -/
def simpleSupportIn (S : Set (SimpleClass M)) : ObjectProperty M :=
  fun X => ∀ i : SimpleClass M, IsSubquotientOf i.rep X → i ∈ S

/-- A simple representative belongs to the subcategory precisely when its label lies in S. -/
@[simp] theorem simpleSupportIn_rep_iff (S : Set (SimpleClass M)) (i : SimpleClass M) :
    simpleSupportIn S i.rep ↔ i ∈ S := by
  refine ⟨fun h => h i (IsSubquotientOf.refl _), ?_⟩
  rintro hi j ⟨A, m, p, mm, ep⟩
  have nz : m ≠ 0 := fun z => Simple.not_isZero j.rep (IsZero.of_epi p (IsZero.of_mono_eq_zero m z))
  have := isIso_of_mono_of_nonzero nz
  let e := (asIso m).inv ≫ p
  have ne : e ≠ 0 := fun z => Simple.not_isZero j.rep (IsZero.of_epi_eq_zero e z)
  have := isIso_of_hom_simple ne
  have eq : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso e⟩
  exact eq ▸ hi

/-- The objects supported on S form a Serre class. -/
instance simpleSupportIn_isSerreClass (S : Set (SimpleClass M)) : (simpleSupportIn S).IsSerreClass where
  exists_zero := by
    refine ⟨0, isZero_zero M, ?_⟩
    rintro i ⟨U, f, p, mf, ep⟩
    exact (Simple.not_isZero i.rep (IsZero.of_epi p (IsZero.of_mono f (isZero_zero M)))).elim
  prop_of_mono f _ h i sub := h i (sub.trans ⟨_, f, 𝟙 _, inferInstance, inferInstance⟩)
  prop_of_epi f _ h i sub := h i (sub.trans ⟨_, 𝟙 _, f, inferInstance, inferInstance⟩)
  prop_X₂_of_shortExact ex h₁ h₃ i sub :=
    (sub.simple_of_shortExact ex).elim (h₁ i) (h₃ i)

/-- Enlarging the set of allowed labels enlarges the supported subcategory. -/
theorem simpleSupportIn_mono {S T : Set (SimpleClass M)} (le : S ⊆ T) :
    simpleSupportIn S ≤ simpleSupportIn T :=
  fun _ h i sub => le (h i sub)

end CatLib
