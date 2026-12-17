/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:47:18 +08:00
-/
module

public import Mathlib.CategoryTheory.Retract

/-! # Propagation of the pentagon in its final argument

A natural map `α : ((W ⊗ X) ⊗ Y) ⟶ W ⊗ (X ⊗ Y)` need not be invertible
or coherent. The five other pentagonal faces of the associahedron on five
inputs imply the pentagon at `Z ⊗ T`, provided `α U V T` is epi for all `U,V`.
No cancellation at other final arguments is needed.
-/

@[expose] public section
open CategoryTheory
namespace CatLib

/-- A tensor bifunctor and a natural reassociation map `α X Y Z`, before
imposing a pentagon or choosing unit constraints. -/
structure TensorReassociation (C : Type*) [Category* C] where
  /-- The tensor product on objects, written `X ⊗ Y`. -/
  tensor : C → C → C
  /-- The tensor product on morphisms, written `f ⊗ₘ g`. -/
  map {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y'
  map_id (X Y : C) : map (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y)
  map_comp {X X' X'' Y Y' Y'' : C} (f : X ⟶ X') (g : Y ⟶ Y') (p : X' ⟶ X'') (q : Y' ⟶ Y'') :
    map f g ≫ map p q = map (f ≫ p) (g ≫ q)
  /-- The forward arrow `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`. -/
  α (X Y Z : C) : tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z)
  naturality {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    map (map f g) h ≫ α X' Y' Z' = α X Y Z ≫ map f (map g h)

namespace TensorReassociation
variable {C : Type*} [Category* C] (A : TensorReassociation C)

/-- Tensor a map on the left with `𝟙 X`. -/
abbrev left (X : C) {Y Z : C} (f : Y ⟶ Z) := A.map (𝟙 X) f

/-- Tensor a map on the right with `𝟙 Z`. -/
abbrev right {X Y : C} (f : X ⟶ Y) (Z : C) := A.map f (𝟙 Z)

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

theorem left_comp (W : C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by
  unfold left
  rw [A.map_comp, Category.id_comp]

theorem right_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (W : C) :
    (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W := by
  unfold right
  rw [A.map_comp, Category.id_comp]

@[reassoc] theorem naturality_first {W X : C} (f : W ⟶ X) (Y Z : C) :
    (f ▷ Y) ▷ Z ≫ A.α X Y Z = A.α W Y Z ≫ f ▷ (Y ⊗ Z) := by
  simpa only [A.map_id] using A.naturality f (𝟙 Y) (𝟙 Z)

@[reassoc] theorem naturality_middle (W : C) {X Y : C} (f : X ⟶ Y) (Z : C) :
    (W ◁ f) ▷ Z ≫ A.α W Y Z = A.α W X Z ≫ W ◁ (f ▷ Z) :=
  A.naturality (𝟙 W) f (𝟙 Z)

@[reassoc] theorem naturality_last (W X : C) {Y Z : C} (f : Y ⟶ Z) :
    (W ⊗ X) ◁ f ≫ A.α W X Z = A.α W X Y ≫ W ◁ X ◁ f := by
  simpa only [A.map_id] using A.naturality (𝟙 W) (𝟙 X) f

@[reassoc] theorem exchange {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    W ◁ g ≫ f ▷ Z = f ▷ Y ≫ X ◁ g := by
  unfold left right
  rw [A.map_comp, A.map_comp, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]

/-- All pentagons with final argument `Z`, keeping `W,X,Y` arbitrary. -/
def PentagonAt (Z : C) : Prop :=
  ∀ W X Y : C, A.α W X Y ▷ Z ≫ A.α W (X ⊗ Y) Z ≫ W ◁ A.α X Y Z =
    A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z)

namespace PentagonAt

variable {A} {Z T : C}

@[reassoc] theorem eq (h : A.PentagonAt Z) (W X Y : C) :
    A.α W X Y ▷ Z ≫ A.α W (X ⊗ Y) Z ≫ W ◁ A.α X Y Z =
      A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z) := h W X Y

@[reassoc] theorem whiskerLeft (h : A.PentagonAt T) (W X Y Z : C) :
    W ◁ (A.α X Y Z ▷ T) ≫ W ◁ A.α X (Y ⊗ Z) T ≫ W ◁ X ◁ A.α Y Z T =
      W ◁ A.α (X ⊗ Y) Z T ≫ W ◁ A.α X Y (Z ⊗ T) := by
  simpa only [A.left_comp] using congrArg (A.left W) (h X Y Z)

@[reassoc] theorem whiskerRight (h : A.PentagonAt Z) (W X Y T : C) :
    (A.α W X Y ▷ Z) ▷ T ≫ A.α W (X ⊗ Y) Z ▷ T ≫ (W ◁ A.α X Y Z) ▷ T =
      A.α (W ⊗ X) Y Z ▷ T ≫ A.α W X (Y ⊗ Z) ▷ T := by
  simpa only [A.right_comp] using congrArg (fun f => A.right f T) (h W X Y)

/-- The five pentagons on `W,X,Y,Z,T` agree after precomposition with
`α ((W ⊗ X) ⊗ Y) Z T`. This diagram chase uses only naturality. -/
theorem precomp_tensor (hZ : A.PentagonAt Z) (hT : A.PentagonAt T) (W X Y : C) :
    A.α ((W ⊗ X) ⊗ Y) Z T ≫ A.α W X Y ▷ (Z ⊗ T) ≫
        A.α W (X ⊗ Y) (Z ⊗ T) ≫ W ◁ A.α X Y (Z ⊗ T) =
      A.α ((W ⊗ X) ⊗ Y) Z T ≫ A.α (W ⊗ X) Y (Z ⊗ T) ≫ A.α W X (Y ⊗ (Z ⊗ T)) := by
  rw [← A.naturality_first_assoc, ← hT.eq_assoc W (X ⊗ Y) Z, ← hT.whiskerLeft W X Y Z,
    ← A.naturality_middle_assoc, hZ.whiskerRight_assoc, hT.eq_assoc W X (Y ⊗ Z),
    ← A.naturality_last, hT.eq_assoc (W ⊗ X) Y Z]

/-- The pentagon propagates to `Z ⊗ T` if reassociation is epi at `T`. -/
theorem tensor (hZ : A.PentagonAt Z) (hT : A.PentagonAt T)
    (epi : ∀ U V : C, Epi (A.α U V T)) : A.PentagonAt (Z ⊗ T) := by
  intro W X Y
  exact (cancel_epi (A.α ((W ⊗ X) ⊗ Y) Z T)).mp (hZ.precomp_tensor hT W X Y)

/-- A retract `Z ↪ T ↠ Z` inherits all pentagons with final argument `T`. -/
theorem of_retract (h : A.PentagonAt T) (r : Retract Z T) : A.PentagonAt Z := by
  intro W X Y
  let S := (W ⊗ X) ⊗ Y
  have split : S ◁ r.i ≫ S ◁ r.r = 𝟙 _ := by
    rw [← A.left_comp, r.retract]
    exact A.map_id _ _
  have epi : Epi (S ◁ r.r) := ⟨fun g g' he => by
    simpa only [← Category.assoc, split, Category.id_comp] using congrArg (S ◁ r.i ≫ ·) he⟩
  apply (cancel_epi (S ◁ r.r)).mp
  dsimp only [S]
  rw [A.exchange_assoc, A.naturality_last_assoc, ← A.left_comp, A.naturality_last,
    A.left_comp, h.eq_assoc, A.naturality_last_assoc, A.naturality_last]

end PentagonAt
end TensorReassociation
end CatLib
