/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:44:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Lex
public import Mathlib.RingTheory.Flat.Basic


/-! # Flat Hom modules preserve the cokernel relations on pairs
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (C D : Type u) [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasFiniteColimits C] [HasFiniteColimits D]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

open scoped TensorProduct

variable {C D}
omit [HasFiniteColimits C] [HasFiniteColimits D] in
theorem compose_left {A B : C} (Y : D) (Z : LinearTensorProduct k C D) (f : A ⟶ B)
    (b : (⟨B,Y⟩ : LinearTensorProduct k C D) ⟶ Z) :
    (Prod.sectL C Y ⋙ exterior k C D).map f ≫ b =
      ((Linear.comp (S := k) A B Z.left f).rTensor (Y ⟶ Z.right)) b := by
  change composition ⟨A,Y⟩ ⟨B,Y⟩ Z (f ⊗ₜ[k] 𝟙 Y) b = _
  induction b using TensorProduct.inductionOn with
  | tmul g h =>
    change (f ≫ g) ⊗ₜ[k] (𝟙 Y ≫ h) = (f ≫ g) ⊗ₜ[k] h
    rw [id_comp]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

omit [HasFiniteColimits C] [HasFiniteColimits D] in
theorem compose_right {A B : D} (X : C) (Z : LinearTensorProduct k C D) (f : A ⟶ B)
    (b : (⟨X,B⟩ : LinearTensorProduct k C D) ⟶ Z) :
    (Prod.sectR X D ⋙ exterior k C D).map f ≫ b =
      ((Linear.comp (S := k) A B Z.right f).lTensor (X ⟶ Z.left)) b := by
  change composition ⟨X,A⟩ ⟨X,B⟩ Z (𝟙 X ⊗ₜ[k] f) b = _
  induction b using TensorProduct.inductionOn with
  | tmul g h =>
    change (𝟙 X ≫ g) ⊗ₜ[k] (f ≫ h) = g ⊗ₜ[k] (f ≫ h)
    rw [id_comp]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem hom_exact {A B : C} (Z : C) (f : A ⟶ B) :
    Function.Exact (Linear.comp (S := k) B (cokernel f) Z (cokernel.π f))
      (Linear.comp (S := k) A B Z f) := by
  intro y
  change f ≫ y = 0 ↔ ∃ z : cokernel f ⟶ Z, cokernel.π f ≫ z = y
  refine ⟨fun h => ⟨_,cokernel.π_desc f y h⟩,?_⟩
  rintro ⟨z,rfl⟩
  rw [cokernel.condition_assoc,zero_comp]

theorem hom_injective {A B : C} (Z : C) (f : A ⟶ B) :
    Function.Injective (Linear.comp (S := k) B (cokernel f) Z (cokernel.π f)) :=
  fun _ _ e => (cancel_epi (cokernel.π f)).mp e

omit [HasFiniteColimits D] in
theorem left_flat (Y : D) [∀ Z : D, Module.Flat k (Y ⟶ Z)] :
    PreservesFiniteColimits (Prod.sectL C Y ⋙ exterior k C D) := by
  apply (preserves_iff _).mpr
  intro A B f Z b hb
  rw [compose_left] at hb
  obtain ⟨c,hc⟩ := (Module.Flat.rTensor_exact (Y ⟶ Z.right) (hom_exact k Z.left f) b).mp hb
  refine ⟨c,?_,fun d hd => ?_⟩
  · exact (compose_left k Y Z (cokernel.π f) c).trans hc
  · apply Module.Flat.rTensor_preserves_injective_linearMap (M := Y ⟶ Z.right) _ (hom_injective k Z.left f)
    exact (compose_left k Y Z (cokernel.π f) d).symm.trans (hd.trans hc.symm)

omit [HasFiniteColimits C] in
theorem right_flat (X : C) [∀ Z : C, Module.Flat k (X ⟶ Z)] :
    PreservesFiniteColimits (Prod.sectR X D ⋙ exterior k C D) := by
  apply (preserves_iff _).mpr
  intro A B f Z b hb
  rw [compose_right] at hb
  obtain ⟨c,hc⟩ := (Module.Flat.lTensor_exact (X ⟶ Z.left) (hom_exact k Z.right f) b).mp hb
  refine ⟨c,?_,fun d hd => ?_⟩
  · exact (compose_right k X Z (cokernel.π f) c).trans hc
  · apply Module.Flat.lTensor_preserves_injective_linearMap (M := X ⟶ Z.left) _ (hom_injective k Z.right f)
    exact (compose_right k X Z (cokernel.π f) d).symm.trans (hd.trans hc.symm)

variable (C D)

/-- Remark 9 for flat Hom modules over a commutative ring. -/
theorem flat [∀ A B : C, Module.Flat k (A ⟶ B)] [∀ A B : D, Module.Flat k (A ⟶ B)] :
    (χ k C D).Full ∧ (χ k C D).Faithful :=
  (embedding_iff k C D).mpr ⟨fun Y => left_flat k Y,fun X => right_flat k X⟩

end CatLib.Kelly.Pairs
