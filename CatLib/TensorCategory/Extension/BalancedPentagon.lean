/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:47:27 +08:00
-/
module

public import CatLib.TensorCategory.Extension.PentagonLoop

/-! # The pentagon respects actions and balancing

For a fixed acting object, write `L,R` for its two translations. The two
outer-action and two middle-balancing squares of the triple comparison
imply that the pentagon loop respects the left action and all three
balancing moves on a fourfold product. The proofs use no pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {H : Type*} [Category* H] (A : TensorReassociation H)
local infixr:70 " ⋆ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

/-- The comparisons for one acting object. Here `l` moves the left action
inwards, `r` moves the right action outwards and `b` balances the two. -/
structure BalancedMove where
  L : H ⥤ H
  R : H ⥤ H
  l (X Y : H) : L.obj (X ⋆ Y) ⟶ (L.obj X ⋆ Y)
  r (X Y : H) : (X ⋆ R.obj Y) ⟶ R.obj (X ⋆ Y)
  b (X Y : H) : (R.obj X ⋆ Y) ⟶ (X ⋆ L.obj Y)
  l_first {X X' : H} (f : X ⟶ X') (Y : H) :
    l X Y ≫ L.map f ▷ Y = L.map (f ▷ Y) ≫ l X' Y
  l_second (X : H) {Y Y' : H} (g : Y ⟶ Y') :
    l X Y ≫ L.obj X ◁ g = L.map (X ◁ g) ≫ l X Y'
  b_first {X X' : H} (f : X ⟶ X') (Y : H) :
    b X Y ≫ f ▷ L.obj Y = R.map f ▷ Y ≫ b X' Y
  b_second (X : H) {Y Y' : H} (g : Y ⟶ Y') :
    b X Y ≫ X ◁ L.map g = R.obj X ◁ g ≫ b X Y'
  left (X Y Z : H) :
    l (X ⋆ Y) Z ≫ l X Y ▷ Z ≫ A.α (L.obj X) Y Z = L.map (A.α X Y Z) ≫ l X (Y ⋆ Z)
  right (X Y Z : H) :
    r (X ⋆ Y) Z ≫ R.map (A.α X Y Z) = A.α X Y (R.obj Z) ≫ X ◁ r Y Z ≫ r X (Y ⋆ Z)
  balance₁ (X Y Z : H) :
    b X Y ▷ Z ≫ A.α X (L.obj Y) Z =
      A.α (R.obj X) Y Z ≫ b X (Y ⋆ Z) ≫ X ◁ l Y Z
  balance₂ (X Y Z : H) :
    r X Y ▷ Z ≫ b (X ⋆ Y) Z ≫ A.α X Y (L.obj Z) =
      A.α X (R.obj Y) Z ≫ X ◁ b Y Z

namespace BalancedMove
variable {k G : Type*} [Field k] [Group G] [Preadditive H] [Linear k H] {A}
    (d : A.BalancedMove) (D : A.GradedStructure k G)

attribute [reassoc] l_first l_second b_first b_second left right balance₁ balance₂

/-- The three nested left lineators intertwine the pentagon loops. -/
theorem loop_left (W X Y Z : H) :
    let f := d.l ((W ⋆ X) ⋆ Y) Z ≫ (d.l (W ⋆ X) Y ≫ d.l W X ▷ Y) ▷ Z
    f ≫ (D.loop (d.L.obj W) X Y Z).hom = d.L.map (D.loop W X Y Z).hom ≫ f := by
  dsimp only
  refine D.loop_square d.L W X Y Z (d.L.obj W) X Y Z _
    (d.l (W ⋆ X ⋆ Y) Z ≫ d.l W (X ⋆ Y) ▷ Z) (d.l W ((X ⋆ Y) ⋆ Z))
    (d.l (W ⋆ X) (Y ⋆ Z) ≫ d.l W X ▷ (Y ⋆ Z)) (d.l W (X ⋆ Y ⋆ Z)) ?_ ?_ ?_ ?_ ?_
  · rw [Category.assoc, ← A.right_comp, Category.assoc, d.left, A.right_comp, d.l_first_assoc]
  · rw [Category.assoc, d.left]
  · exact d.l_second _ _
  · simp only [A.right_comp, Category.assoc, A.naturality_first, d.left_assoc]
  · rw [Category.assoc, d.left]

/-- Balance between the first and second tensor factors. -/
theorem loop_balance₁ (W X Y Z : H) :
    let f := (d.b W X ▷ Y) ▷ Z
    f ≫ (D.loop W (d.L.obj X) Y Z).hom = (D.loop (d.R.obj W) X Y Z).hom ≫ f := by
  dsimp only
  refine D.loop_square (𝟭 H) (d.R.obj W) X Y Z W (d.L.obj X) Y Z _
    ((d.b W (X ⋆ Y) ≫ W ◁ d.l X Y) ▷ Z)
    (d.b W ((X ⋆ Y) ⋆ Z) ≫ W ◁ (d.l (X ⋆ Y) Z ≫ d.l X Y ▷ Z))
    (d.b W X ▷ (Y ⋆ Z)) (d.b W (X ⋆ Y ⋆ Z) ≫ W ◁ d.l X (Y ⋆ Z)) ?_ ?_ ?_ ?_ ?_
  · rw [Functor.id_map, ← A.right_comp, d.balance₁, A.right_comp]
  · simp only [Functor.id_map, A.right_comp, A.left_comp, Category.assoc, A.naturality_middle,
      d.balance₁_assoc]
  · rw [Functor.id_map, Category.assoc, ← A.left_comp, Category.assoc, d.left, A.left_comp,
      d.b_second_assoc]
  · exact A.naturality_first _ _ _
  · exact d.balance₁ _ _ _

/-- Balance between the two middle tensor factors. -/
theorem loop_balance₂ (W X Y Z : H) :
    let f := (d.r W X ▷ Y ≫ d.b (W ⋆ X) Y) ▷ Z
    f ≫ (D.loop W X (d.L.obj Y) Z).hom = (D.loop W (d.R.obj X) Y Z).hom ≫ f := by
  dsimp only
  refine D.loop_square (𝟭 H) W (d.R.obj X) Y Z W X (d.L.obj Y) Z _
    ((W ◁ d.b X Y) ▷ Z) (W ◁ (d.b X Y ▷ Z))
    (d.r W X ▷ (Y ⋆ Z) ≫ d.b (W ⋆ X) (Y ⋆ Z) ≫ (W ⋆ X) ◁ d.l Y Z)
    (W ◁ (d.b X (Y ⋆ Z) ≫ X ◁ d.l Y Z)) ?_ ?_ ?_ ?_ ?_
  · rw [Functor.id_map, ← A.right_comp, Category.assoc, d.balance₂, A.right_comp]
  · exact A.naturality_middle _ _ _
  · rw [Functor.id_map, ← A.left_comp, d.balance₁, A.left_comp]
  · simp only [Functor.id_map, A.right_comp, Category.assoc, d.balance₁, A.naturality_first_assoc]
  · simp only [Functor.id_map, A.left_comp, Category.assoc, A.naturality_last, d.balance₂_assoc]

/-- Balance between the third and fourth tensor factors. -/
theorem loop_balance₃ (W X Y Z : H) :
    let f := d.r (W ⋆ X) Y ▷ Z ≫ d.b ((W ⋆ X) ⋆ Y) Z
    f ≫ (D.loop W X Y (d.L.obj Z)).hom = (D.loop W X (d.R.obj Y) Z).hom ≫ f := by
  dsimp only
  refine D.loop_square (𝟭 H) W X (d.R.obj Y) Z W X Y (d.L.obj Z) _
    ((W ◁ d.r X Y ≫ d.r W (X ⋆ Y)) ▷ Z ≫ d.b (W ⋆ X ⋆ Y) Z)
    (W ◁ (d.r X Y ▷ Z ≫ d.b (X ⋆ Y) Z))
    ((W ⋆ X) ◁ d.b Y Z) (W ◁ X ◁ d.b Y Z) ?_ ?_ ?_ ?_ ?_
  · rw [Functor.id_map, Category.assoc, d.b_first, ← Category.assoc, ← A.right_comp,
      d.right, A.right_comp, Category.assoc]
  · simp only [Functor.id_map, A.right_comp, A.left_comp, Category.assoc, d.balance₂,
      A.naturality_middle_assoc]
  · rw [Functor.id_map, ← A.left_comp, Category.assoc, d.balance₂, A.left_comp]
  · rw [Functor.id_map, Category.assoc, d.balance₂]
  · exact A.naturality_last _ _ _

end BalancedMove
end CatLib.TensorReassociation
