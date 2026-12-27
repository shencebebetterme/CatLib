/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.SimpleObjectClass
/-
The state sum of Douglas and Reutter of a graph.
-/
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.TwoCategory.StateSum.State
public import CatLib.CategoryTheory.Bicategory.SimpleClassCount

@[expose] public section
open CatLib.TwoCategory (SimpleObjectClass)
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
  refine ⟨{
    obj := Set.range (SimpleObjectClass.obj (B := B))
    hom := fun A X Y => {f | A ∈ Set.range (SimpleObjectClass.obj (B := B)) ∧
      X ∈ Set.range (SimpleObjectClass.obj (B := B)) ∧
      Y ∈ Set.range (SimpleObjectClass.obj (B := B)) ∧
      f ∈ Set.range (fun q : CatLib.SimpleClass (M.tensorObj A X ⟶ Y) => q.rep)}
    isSimple_of_mem := ?_
    simple_of_mem := fun hf => by
      obtain ⟨_, _, _, q, rfl⟩ := hf
      infer_instance
    mem_obj_of_mem_hom := fun hf => ⟨hf.1, hf.2.1, hf.2.2.1⟩
    existsUnique_obj := ?_
    existsUnique_hom := ?_ }⟩
  · rintro _ ⟨q, rfl⟩
    exact q.simple
  · exact SimpleObjectClass.existsUnique_in_range
  · intro A X Y f hA hX hY hf
    obtain ⟨g, ⟨hg, he⟩, hu⟩ := CatLib.SimpleClass.existsUnique_in_range f hf
    exact ⟨g, ⟨⟨hA, hX, hY, hg⟩, he⟩, fun _ h => hu _ ⟨h.1.2.2.2, h.2⟩⟩

end DouglasReutter
