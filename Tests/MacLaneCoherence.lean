/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:34:03 +08:00
-/
import papers.P1963_MacLane_NaturalAssociativity.Main

/-! # Coherence before a unit has been chosen, and repeated variables -/

open CatLib CategoryTheory CatLib.TensorReassociation CatLib.StringDiagram
open CatLib.StringDiagram.Boundary
noncomputable section

section
variable {C : Type*} [Category* C] {A : TensorReassociation C}
  (i : ∀ X Y Z, IsIso (A.α X Y Z)) (s : A.Commutor)

-- No monoidal category or coherence instance for C is available.
example (h : ∀ Z, A.PentagonAt Z) (hs : s.Involutive) (hh : s.Hexagon) (n : ℕ) :
    MacLane.Iterates (n := n) (MacLane.commutative (iso_onFunctors _ i) (s.onFunctors _)) :=
  (MacLane.commutative_iterates_iff i s).mpr ⟨h, hs, hh⟩ n

-- Recover the pentagon from equality of the natural transformations.
example (h : ∀ n, MacLane.Iterates (n := n) (MacLane.associative (iso_onFunctors _ i))) :
    ∀ Z, A.PentagonAt Z :=
  (MacLane.associative_iterates_iff i).mp h

-- A single triangle suffices for all arities.
example {K : C} (L : A.tensorLeft K ≅ 𝟭 C) (h : ∀ Z, A.PentagonAt Z)
    (hs : s.Involutive) (hh : s.Hexagon) (ht : s.Triangle L) (n : ℕ) :
    MacLane.Iterates (n := n) (MacLane.unital (iso_onFunctors _ i) (s.onFunctors _)
      (identityOnFunctors _ L)) := by
  have : A.Coherent := ⟨i, h⟩
  intro _ _ _ _ _ _
  exact (MacLane.unital_iterates_iff i s L).mpr ⟨h, hs, hh, s.unitEquations L ht, ht⟩ n
end

section
variable {I : Type*} {a b : Boundary I} {C : Type*}
  [Category* C] [MonoidalCategory C] [SymmetricCategory C]

-- Repeated labels are permitted. The test tuple uses distinct entries.
example (c : I → C) (p q : StructuralPath I a b)
    (h : (p.iso (fun _ => a.Port)).hom (a.fill id) =
         (q.iso (fun _ => a.Port)).hom (a.fill id)) :
    p.iso c = q.iso c :=
  Iso.ext (p.coherence_of_route c q ((p.tuple_eq_iff q).mp h))

example (i : I) : (StructuralPath.swap (.wire i) (.wire i)).naturalIso (Type 0) ≠
    (StructuralPath.refl (.wire i ⋆ᵇ .wire i)).naturalIso (Type 0) := by
  intro e
  have h := DFunLike.congr_fun ((StructuralPath.types_iff _ _).mp e) (Sum.inl ())
  change (Sum.inr () : Unit ⊕ Unit) = Sum.inl () at h
  cases h

example (r : b.Port ≃ a.Port) (h : ∀ i, a.letter (r i) = b.letter i) (c : I → C) :
    ∃! e : a.obj c ≅ b.obj c, ∃ p : StructuralPath I a b, p.route = r ∧ p.iso c = e :=
  Routing.unique c ⟨r, h⟩

end

#print axioms MacLane.Iterates
#print axioms MacLane.associative_iterates_iff
#print axioms MacLane.commutative_iterates_iff
#print axioms MacLane.unital_iterates_iff
#print axioms MacLane.CoherentAt
#print axioms MacLane.associative_iff
#print axioms MacLane.commutative_iff
#print axioms MacLane.unital_iff
#print axioms MacLane.unital_coherence
#print axioms Commutor.unitEquations
#print axioms Commutor.symmetric
#print axioms FormalUnit.fullyFaithful
#print axioms FormalUnit.monoidal
#print axioms FormalUnit.inclusionComparison
#print axioms Commutor.extend_hexagon
#print axioms MacLane.reflect
#print axioms MacLane.symmetric_reflect
#print axioms StructuralPath.subst_natural
#print axioms StructuralPath.separate_natural
#print axioms StructuralPath.equal_of_factors
#print axioms StructuralPath.coherence
#print axioms StructuralPath.letter_route
#print axioms StructuralPath.coherence_of_route
#print axioms StructuralPath.nonempty_iff
#print axioms StructuralPath.exists_route
#print axioms StructuralPath.iso_naturality
#print axioms StructuralPath.naturalIso_eq
#print axioms StructuralPath.naturalIso_eq_of_route
#print axioms StructuralPath.read_iso
#print axioms StructuralPath.tuple_eq_iff
#print axioms StructuralPath.types_iff
#print axioms StructuralPath.naturalIso_eq_of_types
#print axioms Routing.unique
#print axioms Routing.iso_trans
#print axioms Routing.iso_pair
#print axioms Routing.iso_swap
#print axioms Routing.injective_types
#print axioms Routing.action
#print axioms Routing.unit_not_injective
