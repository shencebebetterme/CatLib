/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Linear.BilinearLift
public import CatLib.TensorCategory.Deligne

/-! # The fully faithful linear functor presenting a Deligne product -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.TensorCategory.IsDeligneProduct

universe v
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]
    {T : C × D ⥤ E}

/-- The Hom isomorphism of a Deligne presentation yields bilinearity. -/
theorem isBilinear (h : IsDeligneProduct k T) : LinearTensorProduct.IsBilinear T k :=
  LinearTensorProduct.IsBilinear.of_homEquiv h.exists_homEquiv

/-- The linear functor on pure pairs is bijective on morphisms. -/
theorem bijective_linearLift_map (h : IsDeligneProduct k T) (p q : LinearTensorProduct k C D) :
    Function.Bijective (h.isBilinear.lift.map : (p ⟶ q) → _) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv p.left q.left p.right q.right
  have eq : h.isBilinear.lift.mapLinearMap k (X := p) (Y := q) = e.toLinearMap :=
    TensorProduct.ext' fun f g =>
      (h.isBilinear.lift_tmul (X := p) (Y := q) f g).trans (he f g).symm
  change Function.Bijective (h.isBilinear.lift.mapLinearMap k (X := p) (Y := q))
  rw [eq]
  exact e.bijective

theorem linearLift_full (h : IsDeligneProduct k T) : h.isBilinear.lift.Full where
  map_surjective {p q} := (h.bijective_linearLift_map p q).2

theorem linearLift_faithful (h : IsDeligneProduct k T) : h.isBilinear.lift.Faithful where
  map_injective {p q} := fun {_ _} heq => (h.bijective_linearLift_map p q).1 heq

/-- Every object of the target is a finite direct sum of images of pure pairs. -/
theorem exists_bicone_linearLift (h : IsDeligneProduct k T) (Z : E) :
    ∃ (n : ℕ) (a : Fin n → LinearTensorProduct k C D)
      (b : Bicone fun i => h.isBilinear.lift.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  obtain ⟨n, X, Y, b, hb, hZ⟩ := h.exists_biproduct Z
  exact ⟨n, fun i => ⟨X i,Y i⟩, b, hb, hZ⟩

end CatLib.TensorCategory.IsDeligneProduct
