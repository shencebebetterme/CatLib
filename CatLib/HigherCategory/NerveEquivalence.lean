/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Nerve
public import CatLib.HigherCategory.WeakEquivalence.Laws
public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.SingleObj

@[expose] public section
/-! # Adjoint functors and equivalences induce weak equivalences of nerves -/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-! ### Equivalences of categories induce weak equivalences -/

section Adjunction

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]

/-- The nerve map of the identity functor is the identity. -/
lemma nerveMap_id : nerveMap (𝟭 C) = 𝟙 (nerve C) := rfl

/-- The nerve map of a composite functor is the composite of the nerve maps. -/
lemma nerveMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := rfl

/-- A natural transformation `F ⟶ G` makes `nerveMap F` and `nerveMap G` have the same class
in the set of homotopy classes of maps between the nerves. -/
lemma homotopyClass_nerveMap_eq {F G : C ⥤ D} (α : F ⟶ G) :
    HomotopyClass.mk (nerveMap F) = HomotopyClass.mk (nerveMap G) :=
  HomotopyClass.mk_eq_of_homotopy (nerveHomotopy α)

/-- A left adjoint induces a weak homotopy equivalence between nerves. -/
theorem isWeakEquivalence_nerveMap_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsWeakEquivalence (nerveMap F) :=
  isWeakEquivalence_of_homotopyInverse (nerveMap F) (nerveMap G)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact (homotopyClass_nerveMap_eq adj.unit).symm)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact homotopyClass_nerveMap_eq adj.counit)

/-- A right adjoint induces a weak homotopy equivalence between nerves. -/
theorem isWeakEquivalence_nerveMap_of_rightAdjoint {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsWeakEquivalence (nerveMap G) :=
  isWeakEquivalence_of_homotopyInverse (nerveMap G) (nerveMap F)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact homotopyClass_nerveMap_eq adj.counit)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact (homotopyClass_nerveMap_eq adj.unit).symm)

/-- An equivalence of categories induces a weak homotopy equivalence between nerves. -/
theorem isWeakEquivalence_nerveMap_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] :
    IsWeakEquivalence (nerveMap F) :=
  isWeakEquivalence_nerveMap_of_adjunction F.asEquivalence.toAdjunction

end Adjunction

/-! ### Homotopies into a nerve are natural -/

section HomotopyNat

variable {K : SSet.{max u v}} {D : Type u} [Category.{v} D] {φ ψ : K ⟶ nerve D}

end HomotopyNat

/-! ### Maps into the nerve of a groupoid -/

section Groupoid

variable {K : SSet.{max u v}} {D : Type u} [Groupoid.{v} D]

end Groupoid

/-! ### The converse for groupoids -/

section Converse

variable {C D : Type u} [Groupoid.{v} C] [Groupoid.{v} D]

end Converse

/-! ### Nerves of groups -/

section Group

end Group

/-! ### A simplicial space with one object whose space of arrows is the nerve of a group -/

section EdgeCochain

variable (G : Type u) [Monoid G]

variable {G} {H : Type u} [Monoid H]

end EdgeCochain

end HigherCat
