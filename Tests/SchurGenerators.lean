import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # A client of the semisimple envelope

Start with just the homogeneous lines over an arbitrary field. The full
subcategory need not have a zero object or binary sums. Its matrix envelope
is equivalent to all finite-dimensional graded spaces.
-/

noncomputable section
open CategoryTheory CatLib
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
