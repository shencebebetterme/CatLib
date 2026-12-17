/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:38:05 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.SimpleSectionObstruction

/-! # Reduction to a classification by concrete group models

The classification statement used by Tau Ceti and AxiomMath enumerates
groups in Type 0 up to isomorphism. It does not assert that every model
is finite or simple. Those properties are transported from the section
itself. The two hypotheses below separate the classification from the
additional proofs about individual finite simple models required by
Howlett–Isaacs §2.
-/

public section
namespace CatLib.IsCentralType

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

/-- A classification at universe zero suffices in every universe.
The local test is required only for an actual simple model satisfying
all of the restrictions on a possible counterexample. -/
theorem isSolvable_of_classification (h : IsCentralType k G)
    {ι : Type*} (M : ι → Type) [∀ i, Group (M i)]
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      ∃ i : ι, Nonempty (S ≃* M i))
    (test : ∀ i : ι, ∀ [Finite (M i)] [IsSimpleGroup (M i)],
      SimpleSectionObstruction.{0,max u v} (M i) → HasHowlettIsaacsPrime.{max u v} (M i)) :
    Group.IsSolvable G := by
  apply h.isSolvable_of_section_primes
  intro S _ _ _ nonab _
  let e : Shrink.{0} S ≃* S := Shrink.mulEquiv
  have : Finite (Shrink.{0} S) := Finite.of_equiv S e.symm.toEquiv
  have : IsSimpleGroup (Shrink.{0} S) := e.isSimpleGroup
  obtain ⟨i,⟨f⟩⟩ := classify (Shrink.{0} S)
  let g := e.symm.trans f
  have : Finite (M i) := Finite.of_equiv S g.toEquiv
  have : IsSimpleGroup (M i) := g.symm.isSimpleGroup
  have noncomm : ¬ IsMulCommutative (M i) := by
    intro comm
    exact nonab (isMulCommutative_iff.mpr fun a b => g.injective (by
      rw [map_mul, map_mul, (isMulCommutative_iff.mp comm) (g a) (g b)]))
  apply HasHowlettIsaacsPrime.of_mulEquiv g
  by_contra no
  exact no (test i (simpleSectionObstruction_of_no_prime noncomm no))

end CatLib.IsCentralType
