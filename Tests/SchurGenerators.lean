/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:54:13 +08:00
-/
import CatLib.CategoryTheory.Semisimple.SchurComparison

/-! # A client of the semisimple envelope

Start with just the homogeneous lines over an arbitrary field. The full
subcategory need not have a zero object or binary sums. Its matrix envelope
is equivalent to all finite-dimensional graded spaces.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib
namespace TestSchurGenerators
universe u
variable (k I : Type u) [Field k]

def lines : ObjectProperty (GradedVec k I) :=
  fun X => ∃ i : I, Nonempty (X ≅ GradedVec.line k i)

def generators : SchurGenerators k I (lines k I).FullSubcategory := by
  let P := lines k I
  let X (i : I) : P.FullSubcategory := ⟨GradedVec.line k i, i, ⟨Iso.refl _⟩⟩
  have split : IsSplit k (GradedVec k I) := by
    intro V _
    obtain ⟨i, ⟨e⟩⟩ := GradedVec.line_iso_simple k V
    exact bijective_algebraMap_end_of_iso e (GradedVec.line_scalars k i)
  exact SchurGenerators.ofFullyFaithful k P.ι P.fullyFaithfulι X (GradedVec.simpleClassEquiv k)
    (fun i => (SimpleClass.repOfIso (GradedVec.line k i)).symm) split (GradedVec.semisimple k)

example : Mat_ (lines k I).FullSubcategory ≌ GradedVec k I :=
  (generators k I).gradedEquivalence

example (i : I) : Simple ((Mat_.embedding _).obj ((generators k I).obj i)) :=
  (generators k I).simple_embedding i

example (M : Mat_ (lines k I).FullSubcategory) [Simple M] :
    ∃ i, Nonempty ((Mat_.embedding _).obj ((generators k I).obj i) ≅ M) :=
  (generators k I).exists_iso_embedding M

example : letI := (generators k I).abelian
    LocallyFinite k (Mat_ (lines k I).FullSubcategory) :=
  (generators k I).locallyFinite

example [Finite I] : letI := (generators k I).abelian
    FiniteAbelianCategory k (Mat_ (lines k I).FullSubcategory) ∧
    IsSplit k (Mat_ (lines k I).FullSubcategory) ∧
    ∀ M : Mat_ (lines k I).FullSubcategory, IsFiniteSemisimple M :=
  ⟨(generators k I).finiteAbelian, (generators k I).split, (generators k I).semisimple⟩

-- The classification also applies before the matrix envelope.
example (M : (lines k I).FullSubcategory) [Simple M] :
    ∃! i, Nonempty ((generators k I).obj i ≅ M) :=
  (generators k I).existsUnique_iso_simple M

#print axioms SchurGenerators.classifiedBy_label

-- Endofunctors of the homogeneous lines are tested before adding sums.
example (F : (lines k I).FullSubcategory ⥤ (lines k I).FullSubcategory)
    [F.Additive] [F.Linear k] (h : ∀ i, 𝟙 (F.obj ((generators k I).obj i)) ≠ 0) :
    F.Faithful :=
  (generators k I).faithful_of_nonzero_generators F h

example (F : (lines k I).FullSubcategory ⥤ (lines k I).FullSubcategory)
    [F.Additive] [F.Linear k] (e : ∀ X, F.obj X ≅ X) : F.FullyFaithful :=
  (generators k I).fullyFaithful_of_idempotent F
    (fun X h z => h (by rw [← (e X).inv_hom_id, ← Category.id_comp (e X).hom, z,
      zero_comp, comp_zero]))
    (fun X => ⟨e (F.obj X)⟩)
    (fun i => ⟨_,⟨Retract.ofIso (e ((generators k I).obj i)).symm⟩⟩)

#print axioms SchurGenerators.hom_finite_all
#print axioms SchurGenerators.faithful_of_nonzero_generators
#print axioms SchurGenerators.full_of_generators
#print axioms SchurGenerators.fullyFaithful_of_idempotent
#print axioms SchurGenerators.ofFullyFaithful
#print axioms SchurGenerators.gradedEquivalence
#print axioms SchurGenerators.simple_embedding
#print axioms SchurGenerators.simpleEquiv
#print axioms SchurGenerators.simpleEquiv_apply
#print axioms SchurGenerators.locallyFinite
#print axioms SchurGenerators.finiteAbelian
#print axioms SchurGenerators.semisimple
#print axioms SchurGenerators.split
#print axioms generators

end TestSchurGenerators
