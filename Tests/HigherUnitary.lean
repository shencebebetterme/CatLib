/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:11:39 +08:00
-/
import CatLib.TwoCategory.StateSum.Unitary.Braided
import CatLib.TwoCategory.StateSum.Unitary.Sewing
import CatLib.Models.Fibonacci.UnitaryModular

/-! # Dagger bicategories, unitary pentagonators and state-sum reflection -/

noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Pointed Pointed.Pentagon
open scoped Bicategory Pseudofunctor.StrongTrans ComplexConjugate ComplexOrder Classical

section Dagger
variable {B : Type*} [Bicategory B] [∀ X Y : B, DaggerCategory (X ⟶ Y)]
  [DaggerBicategory B] {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X}

example (a : Bicategory.Adjunction f g) : Bicategory.Adjunction g f :=
  DaggerBicategory.reverse a

example (a : Bicategory.Adjunction f g) :
    (DaggerBicategory.reverse a).unit = dagger a.counit := rfl

example : UnitaryMonoidalCategory (X ⟶ X) := inferInstance

end Dagger

/-- The Fibonacci category in its graded Hilbert presentation has a dagger delooping. -/
example : DaggerPseudofunctor (Gray.Braided.unitTensor Fibonacci.HilbertCategory).tensor :=
  Gray.Braided.unitary_deloop _

example : CStarBicategory (MonoidalSingleObj Fibonacci.HilbertCategory) :=
  (deloop_unitary _).1

example : CStarBicategory (Unitary.Line Klein) := inferInstance

example : DaggerPseudofunctor (Unitary.Line.tensor Klein) := Unitary.Line.tensor_dagger _

private def klein : Model Klein Circle :=
  Model.twist Binary.phase_cocycle Binary.phase_normalized

example : IsUnitaryIso (Unitary.unitaryModification klein.pentagon) :=
  Unitary.pentagon_unitary _

example (a b c d : Klein) :
    Unitary.Line.read (Unitary.Line.simplex klein a b c d).val.inv =
      conj (Binary.phase a b c d : ℂ) :=
  Unitary.Line.simplex_reverse _ _ _ _ _

example : klein.cocycle.cohomologyClass ≠ 0 := Binary.phase_nontrivial

section Sum
open StateSum
variable {I V G : Type*} [Group G] [Fintype G] [Fintype V] (M : Model G ℂˣ)

example {C : Chain V} (h : Closed C) : Z M (opposite C) = conj (Z M C) :=
  Z_opposite M h

example [Finite I] (C : I → Chain V)
    (e : ∀ i j x y, Edge (C i) x y ↔ Edge (C j) x y)
    (h : ∀ i j, Closed (C i ++ opposite (C j))) : (paired M C).PosSemidef :=
  paired_positive M C e h

example {J S U : Type*} [Fintype S] [Fintype U] [Fintype I] [Finite J]
    {P Q : List (Tet S)} (F : J → Chain (S ⊕ U)) (p : I → S × S)
    (e : ∀ i, Boundary.Fits p (F i)) (b : ∀ i, Boundary.Fills P Q (F i)) :
    (Matrix.of fun i j => Z M (Boundary.sewn (F i) (F j))).PosSemidef :=
  Boundary.positive_of_fills M F p e b

end Sum

#print axioms DaggerBicategory.horizontal_dagger
#print axioms DaggerBicategory.reverse
#print axioms DaggerBicategory.adjunctionEquiv
#print axioms DaggerBicategory.adjoints_iff
#print axioms DaggerBicategory.endUnitary
#print axioms CStarCategory.mapEndStar
#print axioms CStarCategory.norm_map_le
#print axioms CStarCategory.norm_map_eq
#print axioms CStarBicategory.norm_horizontal_le
#print axioms CStarBicategory.horizontal_double_zero
#print axioms CStarBicategory.horizontal_double_norm
#print axioms DaggerPseudofunctor.comp
#print axioms UnitaryTransformation.comp
#print axioms UnitaryTransformation.adjoint
#print axioms UnitaryTransformation.dagger_app
#print axioms deloop_unitary
#print axioms endUnitaryFusion
#print axioms Gray.MonoidStructure.braiding_unitary
#print axioms Gray.IsFusion.unitaryBraidedOmega
#print axioms Gray.Braided.unitary_iff
#print axioms Gray.Braided.unitary_deloop
#print axioms Unitary.polar_gauge
#print axioms Unitary.exists_unitary
#print axioms Unitary.classEquiv
#print axioms Unitary.fourthEquiv
#print axioms Unitary.finite_fourth
#print axioms Unitary.pentagon_unitary
#print axioms Unitary.comparison_unitary
#print axioms Unitary.change_unitary
#print axioms Unitary.inverse_face
#print axioms Unitary.reflected_coherence
#print axioms Unitary.Line.cstarBicategory
#print axioms Unitary.Line.double
#print axioms Unitary.Line.embed_dagger
#print axioms Unitary.Line.tensor_dagger
#print axioms Unitary.Line.unitaryEquiv
#print axioms Unitary.Line.simplex_reverse
#print axioms StateSum.amplitude_conjugate
#print axioms StateSum.Z_opposite
#print axioms StateSum.norm_Z_le
#print axioms StateSum.Z_diagonal_double
#print axioms StateSum.paired_gram
#print axioms StateSum.paired_positive
#print axioms StateSum.lineWeight_opposite
#print axioms StateSum.Z_line
#print axioms StateSum.wave_opposite
#print axioms StateSum.wave_rename
#print axioms StateSum.interface_gram
#print axioms StateSum.interface_positive
#print axioms StateSum.transparent_of_edges
#print axioms StateSum.Boundary.shared
#print axioms StateSum.Boundary.activeEquiv
#print axioms StateSum.Boundary.Fills.closed
#print axioms StateSum.Boundary.sewn_phase
#print axioms StateSum.Boundary.gram_phase
#print axioms StateSum.Boundary.gram
#print axioms StateSum.Boundary.positive_phase
#print axioms StateSum.Boundary.positive
#print axioms StateSum.Boundary.positive_of_fills
#print axioms StateSum.Boundary.rank_eq
#print axioms StateSum.Boundary.rank_le

end CatLib.TwoCategory
