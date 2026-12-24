/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:02:25 +08:00
-/
import papers.P1993_Joyal_Street_BraidedTensorCategories.Main

/-! # Artin coherence in arbitrary braided categories -/

open CategoryTheory MonoidalCategory CatLib CatLib.StringDiagram CatLib.StringDiagram.Boundary
noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {I : Type*} {a b : Boundary I}

-- An arbitrary arrow on a strand, with no invertibility hypothesis.
example (F G : Braid ⥤ C) [F.Braided] [G.Braided] (f : F.obj Braid.strand ⟶ G.obj Braid.strand) :
    ∃! t : F ⟶ G, NatTrans.IsMonoidal t ∧ t.app Braid.strand = f :=
  Braid.existsUnique_transformation f

example (X : C) : (Braid.evaluate X).Braided := inferInstance

example : BraidedFunctor Braid C ≌ C := Braid.universal C

-- This equivalence also covers infinitely many colours.
example : BraidedFunctor (FreeBraided I) C ≌ (I → C) := FreeBraided.universal I C

example (c : I → C) (p q : StructuralPath I a b) (h : p.braid = q.braid) :
    p.iso c = q.iso c :=
  Iso.ext (p.braided_coherence c q h)

example (p q : StructuralPath I a b) (h : FreeBraided.ofPath p = FreeBraided.ofPath q) :
    p.naturalIso C = q.naturalIso C :=
  p.naturalIso_eq_of_braid C q ((FreeBraided.ofPath_eq p q).mp h)

example (f : a.strands ⟶ b.strands) (h : (Braid.evaluate I).map f a.labels = b.labels) :
    ∃ p : StructuralPath I a b, p.underlying = f :=
  (Braid.realization_iff a b f).mpr h

-- A double crossing does not have the braid of the identity.
example :
    let p := (StructuralPath.swap (.wire false) (.wire true)).trans (.swap _ _)
    let q := StructuralPath.refl (.wire false ⋆ᵇ .wire true)
    p.route = q.route ∧ FreeBraided.ofPath p ≠ FreeBraided.ofPath q := by
  have h := StructuralPath.permutation_not_sufficient false true
  exact ⟨h.1, fun e => h.2 ((FreeBraided.ofPath_eq _ _).mp e)⟩

#print axioms ArtinBraid.insert_commute
#print axioms ArtinBraid.juxtapose_mul
#print axioms ArtinBraid.block_add_left
#print axioms ArtinBraid.block_add_right
#print axioms ArtinBraid.block_natural
#print axioms Braid.autEquiv
#print axioms Braid.strict
#print axioms Braid.braided
#print axioms Braid.crossing
#print axioms Braid.hom_induction
#print axioms Braid.concat_action_left
#print axioms Braid.concat_action_right
#print axioms Braid.evaluate_generator
#print axioms preservesCrossing_of_generators
#print axioms Braid.braided_iff
#print axioms Braid.evaluateBraided
#print axioms Braid.existsUnique_transformation
#print axioms Braid.fullyFaithful
#print axioms Braid.universal
#print axioms Braid.universal_inverse
#print axioms Limits.FormalCoproduct.monoidal
#print axioms Limits.FormalCoproduct.braided
#print axioms Limits.FormalCoproduct.inclBraided
#print axioms Limits.FormalCoproduct.Subfamily.tensor
#print axioms StructuralPath.join_hom
#print axioms StructuralPath.reflect_eq
#print axioms StructuralPath.uniform
#print axioms StructuralPath.braided_coherence
#print axioms StructuralPath.braided_coherence_iff
#print axioms StructuralPath.braided_naturalIso_iff
#print axioms StructuralPath.carries_labels
#print axioms Braid.realization_iff
#print axioms FreeBraided.ofPath_eq
#print axioms FreeBraided.generated
#print axioms FreeBraided.braided
#print axioms FreeBraided.interpret_path
#print axioms FreeBraided.interpretBraided
#print axioms FreeBraided.comparison
#print axioms FreeBraided.comparisonMonoidal
#print axioms FreeBraided.fullyFaithful
#print axioms FreeBraided.universal
#print axioms FreeBraided.universal_inverse
#print axioms ArtinBraid.generator_square_ne_one
#print axioms Braid.double_crossing_ne_id
#print axioms StructuralPath.route_of_braid
#print axioms StructuralPath.permutation_not_sufficient
#print axioms StructuralPath.permutation_coherence_iff
