/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:21:45 +08:00
-/
module

public import CatLib.TwoCategory.Diagram.Comparison
public import CatLib.TwoCategory.Diagram.Induced

/-! # Lifting a diagram with prescribed representatives

Suppose that a pseudofunctor is an equivalence on all hom categories.
Given a diagram in its target, specify an object above each vertex and
an equivalence to that vertex. These choices extend to a lifting of the
entire diagram with a pseudonatural comparison. Distinct vertices may
have the same image and different choices of representatives.

We use the bicategory induced by the disjoint union of the two object
maps. The original objects provide the local equivalences in Whitehead's
construction. The extra labels allow independent choices at each vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {A B J : Type*} [Bicategory A] [Bicategory B] [Bicategory J]
  (F : A ⥤ᵖ B) (T : J ⥤ᵖ B)

namespace Label

abbrev objects := Sum.elim F.obj T.obj

/-- Regard the original pseudofunctor as landing in the induced bicategory. -/
abbrev left :
    letI := inducedBicategory (objects F T)
    A ⥤ᵖ A ⊕ J :=
  inducedDiagram (objects F T) F Sum.inl rfl

/-- Label each vertex by its index in the source diagram. -/
abbrev right :
    letI := inducedBicategory (objects F T)
    J ⥤ᵖ A ⊕ J :=
  inducedDiagram (objects F T) T Sum.inr rfl

variable (p : J → A) (e : ∀ j, Bicategory.Equivalence (F.obj (p j)) (T.obj j))

/-- Original objects keep their own labels, new vertices use the supplied comparisons. -/
def equivalence :
    letI := inducedBicategory (objects F T)
    ∀ x : A ⊕ J, Bicategory.Equivalence ((left F T).obj (Sum.elim id p x)) x := by
  let := inducedBicategory (objects F T)
  rintro (a|j)
  · exact Bicategory.Equivalence.id _
  · exact inducedEquivalence (objects F T) (x := Sum.inl (p j)) (y := Sum.inr j) (e j)

variable [∀ a b, (F.mapFunctor a b).IsEquivalence]

theorem localEquivalence :
    letI := inducedBicategory (objects F T)
    ∀ a b, ((left F T).mapFunctor a b).IsEquivalence := by
  let := inducedBicategory (objects F T)
  exact fun a b => inferInstanceAs (F.mapFunctor a b).IsEquivalence

/-- The inverse at a new vertex is its specified representative. -/
def inverse :
    letI := inducedBicategory (objects F T)
    (A ⊕ J) ⥤ᵖ A := by
  let := inducedBicategory (objects F T)
  let := localEquivalence F T
  exact Whitehead.inverse (left F T) (Sum.elim id p) (equivalence F T p e)

end Label

variable [∀ a b, (F.mapFunctor a b).IsEquivalence]
  (p : J → A) (e : ∀ j, Bicategory.Equivalence (F.obj (p j)) (T.obj j))

/-- Lift a diagram across local equivalences with independently chosen objects. -/
def lift : J ⥤ᵖ A := by
  let := inducedBicategory (Label.objects F T)
  exact (Label.right F T).comp (Label.inverse F T p e)

@[simp] theorem lift_obj (j : J) : (lift F T p e).obj j = p j := rfl

/-- The specified equivalences are the components of a single strong transformation. -/
def comparison : (lift F T p e).comp F ⟶ T := by
  let := inducedBicategory (Label.objects F T)
  let := Label.localEquivalence F T
  let η := restrictComparison (Label.right F T) (Whitehead.counitTrans (Label.left F T)
    (Sum.elim id p) (Label.equivalence F T p e))
  exact {
    app := fun j => (e j).hom
    naturality := fun f => η.naturality f
    naturality_naturality := fun w => η.naturality_naturality w
    naturality_id := fun j => η.naturality_id j
    naturality_comp := fun f g => η.naturality_comp f g }

@[simp] theorem comparison_app (j : J) : (comparison F T p e).app j = (e j).hom := rfl

theorem comparison_isEquivalence : Bicategory.IsEquivalence (comparison F T p e) :=
  StrongTrans.isEquivalence_of_app _ (fun j => (e j).isEquivalence)

theorem lift_equivalence :
    Nonempty (Bicategory.Equivalence ((lift F T p e).comp F) T) :=
  StrongTrans.equivalent_of_app (comparison F T p e) (fun j => (e j).isEquivalence)

end CatLib.TwoCategory.Diagram
