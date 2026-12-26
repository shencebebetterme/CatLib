/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.HomTensor.
-/
module
public import CatLib.TensorCategory.HomTensor

@[expose] public section
/-! # Functors of two variables that are isomorphisms on tensor products of morphism spaces -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A biproduct of a finite family is also a biproduct of any family that is isomorphic to
it member by member. -/
theorem exists_bicone_of_iso {J : Type*} [Fintype J] {F G : J → E} (i : ∀ j, F j ≅ G j)
    (b : Bicone F) (hb : b.IsBilimit) :
    ∃ b' : Bicone G, Nonempty b'.IsBilimit ∧ b'.pt = b.pt := by
  classical
  let b' : Bicone G :=
    { pt := b.pt
      π := fun j => b.π j ≫ (i j).hom
      ι := fun j => (i j).inv ≫ b.ι j
      ι_π := fun j j' => by
        by_cases hj : j = j'
        · subst hj
          simp
        · simp [hj, bicone_ι_π_ne_assoc b hj] }
  refine ⟨b', ⟨isBilimitOfTotal b' ?_⟩, rfl⟩
  simpa [b'] using IsBilimit.total hb

end CatLib.TensorCategory
