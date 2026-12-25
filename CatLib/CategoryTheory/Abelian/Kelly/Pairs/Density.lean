/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:49:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Property
public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Lex
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Pointwise


/-! # Density and pointwise extension for the tensor product

The category of pairs has two independent copies of each pair,
obtained by taking a biproduct in just one variable. This implies
ordinary density even if the original pairs do not embed faithfully.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (C D : Type u) [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasFiniteColimits C] [HasFiniteColimits D]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

omit [HasFiniteColimits D] in
theorem doubles : Doubles (LinearTensorProduct k C D) := by
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  rintro ⟨A,Y⟩
  let G := Prod.sectL C Y ⋙ exterior k C D
  refine ⟨G.obj (A ⊞ A),G.map biprod.inl,G.map biprod.inr,G.map biprod.fst,G.map biprod.snd,
    ?_,?_,?_,?_⟩
  all_goals rw [← G.map_comp]
  · rw [biprod.inl_fst,G.map_id]
    rfl
  · rw [biprod.inl_snd,G.map_zero]
  · rw [biprod.inr_fst,G.map_zero]
  · rw [biprod.inr_snd,G.map_id]
    rfl

/-- Lemma 8 for the functor (4). -/
theorem dense_free : (free k (relations k C D)).IsDense :=
  free_dense k _ (doubles k C D)

/-- Right exactness on both slices in the ambient category. -/
theorem free_right_exact :
    bilinear k C D _ (exterior k C D ⋙ free k (relations k C D)) :=
  (respects_iff k _).mp (free_respects k _)

/-- The universal functor (5) is also dense. -/
theorem dense : (χ k C D).IsDense := gen_dense (doubles k C D)

variable {k C D}

/-- The universal right exact extension is a pointwise left Kan extension. -/
def kan (F : Rex k (Product k C D) E)
    (H : LinearTensorProduct k C D ⥤ E) (e : χ k C D ⋙ F.obj ≅ H) :
    (Functor.LeftExtension.mk F.obj e.inv).IsPointwiseLeftKanExtension := by
  have := additive _ F.property.1
  have : F.obj.Linear k := F.property.2
  have : PreservesFiniteColimits F.obj := F.property.1
  exact pointwise F.obj (doubles k C D) e

end CatLib.Kelly.Pairs
