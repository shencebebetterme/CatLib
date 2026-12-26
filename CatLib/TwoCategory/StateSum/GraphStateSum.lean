/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The state sum of Douglas and Reutter of a graph.
-/
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.TwoCategory.StateSum.State
public import CatLib.CategoryTheory.Bicategory.SimpleClassCount

@[expose] public section
/-! # State sums of graphs -/

namespace DouglasReutter

open CategoryTheory Bicategory TensorActions PreAbstractSimplicialComplex

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)]

/-- A simplicial skeleton exists: one simple object is chosen in each class of simple objects
under equivalence, and one 1-morphism in each class of simple 1-morphisms under isomorphism. -/
theorem nonempty_skeleton_semistrictMonoidal (M : TensorActions B) : Nonempty (Skeleton M) := by
  classical
  let R : {X : B // IsSimple X} → {X : B // IsSimple X} → Prop :=
    fun X Y => Nonempty (Bicategory.Equivalence X.1 Y.1)
  have hR : _root_.Equivalence R :=
    equivalence_nonempty_equivalence fun X : {X : B // IsSimple X} => X.1
  refine ⟨{
    obj := Set.range fun q : Quot R => (q.out).1
    hom := fun A X Y => {f | A ∈ Set.range (fun q : Quot R => (q.out).1) ∧
      X ∈ Set.range (fun q : Quot R => (q.out).1) ∧
      Y ∈ Set.range (fun q : Quot R => (q.out).1) ∧ Simple f ∧
      (Quotient.mk (isIsomorphicSetoid _) f).out = f}
    isSimple_of_mem := ?_
    simple_of_mem := fun hf => hf.2.2.2.1
    mem_obj_of_mem_hom := fun hf => ⟨hf.1, hf.2.1, hf.2.2.1⟩
    existsUnique_obj := ?_
    existsUnique_hom := ?_ }⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · intro A hA
    refine ⟨(Quot.mk R ⟨A, hA⟩).out.1, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
    · exact hR.symm (hR.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq (Quot.mk R ⟨A, hA⟩))))
    · rintro _ ⟨⟨q, rfl⟩, hq⟩
      exact congrArg (fun p : Quot R => p.out.1)
        ((Quot.out_eq q).symm.trans (Quot.sound hq).symm)
  · intro A X Y f hA hX hY hf
    have he : Nonempty (f ≅ (Quotient.mk (isIsomorphicSetoid _) f).out) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (isIsomorphicSetoid _) f)).symm
    refine ⟨_, ⟨⟨hA, hX, hY, Simple.of_iso he.some.symm, ?_⟩, he⟩, ?_⟩
    · rw [Quotient.out_eq]
    · rintro g ⟨⟨_, _, _, _, hg⟩, hfg⟩
      rw [← hg]
      exact congrArg Quotient.out (Quotient.sound hfg).symm

end DouglasReutter
