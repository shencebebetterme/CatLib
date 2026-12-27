/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:15:16 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

@[expose] public section

/-!
# Comparing the two bases of a triangular prism

Given products on the faces and a square on each of the three
tetrahedra, trivializations of the three vertical edges induce a
multiplicative comparison between the two horizontal triangles.
-/

noncomputable section
namespace CategoryTheory.MonoidalCategory
universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {A B C A' B' C' U V W X Y Z : D}

/-- The two paths around a lateral face with trivialized vertical edges. -/
def prismEdge (u : 𝟙_ D ⟶ U) (v : 𝟙_ D ⟶ V) (l : A ⊗ V ⟶ X) (r : U ⊗ A' ⟶ X)
    [IsIso u] [IsIso r] : A ⟶ A' :=
  (ρ_ A).inv ≫ A ◁ v ≫ l ≫ inv ((λ_ A').inv ≫ u ▷ A' ≫ r)

@[reassoc]
theorem prismEdge_comp (u : 𝟙_ D ⟶ U) (v : 𝟙_ D ⟶ V) (l : A ⊗ V ⟶ X) (r : U ⊗ A' ⟶ X)
    [IsIso u] [IsIso r] :
    prismEdge u v l r ≫ (λ_ A').inv ≫ u ▷ A' ≫ r = (ρ_ A).inv ≫ A ◁ v ≫ l := by
  simp [prismEdge]

theorem prismEdge_tensor (u : 𝟙_ D ⟶ U) (v : 𝟙_ D ⟶ V) (w : 𝟙_ D ⟶ W)
    [IsIso u] [IsIso v]
    (p : A ⊗ B ⟶ C) (p' : A' ⊗ B' ⟶ C')
    (lX : A ⊗ V ⟶ X) (rX : U ⊗ A' ⟶ X)
    (lY : B ⊗ W ⟶ Y) (rY : V ⊗ B' ⟶ Y)
    (lZ : C ⊗ W ⟶ Z) (rZ : U ⊗ C' ⟶ Z) [IsIso rX] [IsIso rY] [IsIso rZ]
    (d : A ⊗ Y ⟶ Z) (e : X ⊗ B' ⟶ Z)
    (h₁ : p ▷ W ≫ lZ = (α_ A B W).hom ≫ A ◁ lY ≫ d)
    (h₂ : lX ▷ B' ≫ e = (α_ A V B').hom ≫ A ◁ rY ≫ d)
    (h₃ : rX ▷ B' ≫ e = (α_ U A' B').hom ≫ U ◁ p' ≫ rZ) :
    p ≫ prismEdge u w lZ rZ =
      (prismEdge u v lX rX ⊗ₘ prismEdge v w lY rY) ≫ p' := by
  let a := (λ_ A').inv ≫ u ▷ A' ≫ rX
  let b := (λ_ B').inv ≫ v ▷ B' ≫ rY
  let c := (λ_ C').inv ≫ u ▷ C' ≫ rZ
  have i : p ≫ (ρ_ C).inv ≫ C ◁ w ≫ lZ =
      A ◁ ((ρ_ B).inv ≫ B ◁ w ≫ lY) ≫ d := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h₁,
      associator_naturality_right_assoc, rightUnitor_tensor_inv_assoc]
    simp
  have j : ((ρ_ A).inv ≫ A ◁ v ≫ lX) ▷ B' ≫ e = A ◁ b ≫ d := by
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, h₂,
      associator_naturality_middle_assoc, triangle_assoc_comp_right_inv_assoc]
    simp [b]
  have h : a ▷ B' ≫ e = p' ≫ c := by
    dsimp only [a,c]
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, h₃,
      associator_naturality_left_assoc, leftUnitor_inv_naturality_assoc,
      whisker_exchange_assoc u, leftUnitor_tensor_inv_assoc]
  rw [← cancel_mono c, Category.assoc, Category.assoc, ← h,
    tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc]
  dsimp only [a,c]
  rw [prismEdge_comp, prismEdge_comp, i, j, ← whiskerLeft_comp_assoc]
  dsimp only [b]
  rw [prismEdge_comp]

end CategoryTheory.MonoidalCategory
