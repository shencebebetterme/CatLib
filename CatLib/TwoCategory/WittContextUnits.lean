/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.WittContext
public import CatLib.TwoCategory.WittEquivalence.UnitSums

@[expose] public section
open CatLib
/-!
# The units of Witt contexts

In a simplex of the 4-groupoid `Witt(sVect)` the category of super vector spaces is identified with
the Müger centre of the endomorphisms of each unit, which are a braided fusion category.

## Main results

* `CatLib.TwoCategory.CentralCat.IsWittEquivalence.not_isZero`: Witt equivalences are not zero.
* `CatLib.TwoCategory.WittContext.mugerCenter_eq`: the Müger centres are `sVect`.
* `CatLib.TwoCategory.WittContext.isFusion`: the units are fusion.
-/

universe w u

open CategoryTheory Bicategory Limits CatLib.TensorCategory

namespace CatLib.TwoCategory

variable {k : Type w} [Field k]

/-- Witt equivalences over `sVect` are not zero. -/
theorem CentralCat.IsWittEquivalence.not_isZero {ι : Type}
    {X : CentralCat.{w, u} k ι (SuperVec k).1} {i j : ι} {x : X.toGrayCat.hom i j}
    (h : X.IsWittEquivalence x) : ¬ IsZero (𝟙 x) := by
  intro h0
  have hz (f : x ⟶ x) : IsZero f := (LinearTwoCat.isZero_comp_right f h0).of_iso (λ_ f).symm
  have := h.isWittEquivalenceOver.fullyFaithful.2
  have h1 : 𝟙 (MonoidalCategoryStruct.tensorUnit (SuperVec k).1) = 0 :=
    (X.central.fn j ⋙ X.toGrayCat.centralLeft x).map_injective
      ((Center.forget _).map_injective ((hz _).eq_of_src _ _))
  have he : Function.Bijective (algebraMap k (End (MonoidalCategoryStruct.tensorUnit
    (SuperVec k).1))) := VecG.unit_end
  exact one_ne_zero (he.1 (((map_one _).trans (congrArg End.of h1)).trans (map_zero _).symm))

namespace WittContext

variable {n : ℕ} (X : WittContext.{w, u} k n)

/-- The functor from `sVect` makes the endomorphisms of each unit nondegenerate. -/
theorem isNondegenerateOver (i : Fin (n + 1)) : IsNondegenerateOver k (X.1.central.fn i) :=
  ((X.2.2.1 i i).2 (X.1.toGrayCat.unit i) (X.1.toGrayCat.unit i)).1.isNondegenerateOver_left

/-- The functor from `sVect` is an equivalence with the Müger centre. -/
theorem mugerCenter_eq (i : Fin (n + 1)) :
    (X.1.central.fn i).Full ∧ (X.1.central.fn i).Faithful ∧
      (X.1.central.fn i).essImage = mugerCenter (X.1.toGrayCat.EndUnit i) :=
  ⟨(isNondegenerateOver X i).fullyFaithful.1, (isNondegenerateOver X i).fullyFaithful.2,
    (isNondegenerateOver X i).essImage_eq⟩

/-- The endomorphisms of each unit are a fusion category. -/
theorem isFusion (i : Fin (n + 1)) : AdmitsFusion k (X.1.toGrayCat.EndUnit i) := by
  obtain ⟨hB, ⟨_, _⟩, ⟨_, _⟩, -⟩ := isNondegenerateOver X i
  have : AdmitsFusion k (SuperVec k).1 := VecG.isFusion
  exact isFusion_of_fullyFaithful k hB (X.1.central.fn i)

/-- No morphism between two objects is zero. -/
theorem not_isZero {i j : Fin (n + 1)} (x : X.1.toGrayCat.hom i j) : ¬ IsZero (𝟙 x) :=
  ((X.2.2.1 i j).2 x x).1.not_isZero

/-- The 2-categories of morphisms are not zero. -/
theorem exists_not_isZero (i j : Fin (n + 1)) : ∃ x : X.1.toGrayCat.hom i j, ¬ IsZero (𝟙 x) :=
  (X.2.2.1 i j).1.elim fun x => ⟨x, not_isZero X x⟩

end WittContext

end CatLib.TwoCategory
