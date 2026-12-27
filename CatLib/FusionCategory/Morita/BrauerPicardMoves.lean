/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:11:57 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardLoop

/-!
# Balanced moves on an ordered set of vertices

Use the two outer linearities and the two balance squares of each
tetrahedron. The five commuting squares are the interval-indexed
form of TensorReassociation.BalancedMove.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard.PreSimplex
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {ι : Type} [Preorder ι] (x : PreSimplex k C ι)
    {i j l m n o : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m} {s : m ≤ n} {t : n ≤ o}

local infixr:70 " ⋆ " => x.mul
local infixr:81 " ◁ " => x.left
local infixl:81 " ▷ " => x.right
variable (T : C)
abbrev lineator (a : x.Obj p) (b : x.Obj q) : T ⊙ₗ (a ⋆ b) ⟶ (T ⊙ₗ a) ⋆ b :=
  ((x.triangle p q).outer.leftIso T a b).hom

abbrev rightLineator (a : x.Obj p) (b : x.Obj q) : a ⋆ (b ⊙ᵣ T) ⟶ (a ⋆ b) ⊙ᵣ T :=
  ((x.triangle p q).outer.rightIso a b T).inv

abbrev balance (a : x.Obj p) (b : x.Obj q) : (a ⊙ᵣ T) ⋆ b ⟶ a ⋆ (T ⊙ₗ b) :=
  ((x.triangle p q).tensor.obj.balance a T b).hom

@[reassoc] theorem l_first {a a' : x.Obj p} (f : a ⟶ a') (b : x.Obj q) :
    x.lineator T a b ≫ (T ⊴ₗ f) ▷ b = T ⊴ₗ (f ▷ b) ≫ x.lineator T a' b := by
  let F := x.triangle p q
  let := F.outer.leftLinear b
  exact (Functor.LaxLeftLinear.μₗ_naturality_right (F.tensor.obj.first b) T f).symm

@[reassoc] theorem l_second (a : x.Obj p) {b b' : x.Obj q} (g : b ⟶ b') :
    x.lineator T a b ≫ (T ⊙ₗ a) ◁ g = T ⊴ₗ (a ◁ g) ≫ x.lineator T a b' :=
  ((x.triangle p q).outer.left_naturality T a g).symm

@[reassoc] theorem b_first {a a' : x.Obj p} (f : a ⟶ a') (b : x.Obj q) :
    x.balance T a b ≫ f ▷ (T ⊙ₗ b) = (f ⊵ᵣ T) ▷ b ≫ x.balance T a' b :=
  (x.triangle p q).tensor.obj.balance_first f T b

@[reassoc] theorem b_second (a : x.Obj p) {b b' : x.Obj q} (g : b ⟶ b') :
    x.balance T a b ≫ a ◁ (T ⊴ₗ g) = (a ⊙ᵣ T) ◁ g ≫ x.balance T a b' :=
  ((x.triangle p q).tensor.obj.balance_second a T g).symm

variable (a : x.Obj p) (b : x.Obj q) (c : x.Obj r)

@[reassoc] theorem move_left :
    x.lineator T (a ⋆ b) c ≫ x.lineator T a b ▷ c ≫ x.α (T ⊙ₗ a) b c =
      T ⊴ₗ (x.α a b c) ≫ x.lineator T a (b ⋆ c) :=
  (x.tetrahedron p q r).property.left T a b c

@[reassoc] theorem move_balance₁ :
    x.balance T a b ▷ c ≫ x.α a (T ⊙ₗ b) c =
      x.α (a ⊙ᵣ T) b c ≫ x.balance T a (b ⋆ c) ≫ a ◁ x.lineator T b c :=
  (x.tetrahedron p q r).property.balance₁ T a b c

@[reassoc] theorem move_balance₂ :
    x.rightLineator T a b ▷ c ≫ x.balance T (a ⋆ b) c ≫ x.α a b (T ⊙ₗ c) =
      x.α a (b ⊙ᵣ T) c ≫ a ◁ x.balance T b c :=
  (x.tetrahedron p q r).property.balance₂ T a b c

@[reassoc] theorem move_right :
    x.rightLineator T (a ⋆ b) c ≫ (x.α a b c ⊵ᵣ T) =
      x.α a b (c ⊙ᵣ T) ≫ a ◁ x.rightLineator T b c ≫ x.rightLineator T a (b ⋆ c) := by
  let V := x.triangle (p.trans q) r
  let S := x.triangle p (q.trans r)
  let f := (x.triangle q r).outer.rightIso b c T
  let v := V.outer.rightIso (a ⋆ b) c T
  let g := S.outer.rightIso a (b ⋆ c) T
  apply (cancel_epi v.hom).mp
  erw [v.hom_inv_id_assoc,← Category.assoc v.hom,(x.tetrahedron p q r).property.right T a b c]
  change _ = (_ ≫ g.hom ≫ (S.tensor.obj.second a).map f.hom) ≫
    (S.tensor.obj.second a).map f.inv ≫ g.inv
  rw [Category.assoc, Category.assoc, ← Category.assoc ((S.tensor.obj.second a).map f.hom),
    ← Functor.map_comp, f.hom_inv_id, (S.tensor.obj.second a).map_id, Category.id_comp,
    g.hom_inv_id, Category.comp_id]

/-- The three nested left lineators intertwine the pentagon loops. -/
theorem loop_left (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s) :
    let f := x.lineator T ((W ⋆ X) ⋆ Y) Z ≫ (x.lineator T (W ⋆ X) Y ≫ x.lineator T W X ▷ Y) ▷ Z
    f ≫ (x.loop (T ⊙ₗ W) X Y Z).hom = T ⊴ₗ (x.loop W X Y Z).hom ≫ f := by
  dsimp only
  refine x.loop_square (MonoidalLeftAction.actionLeft _ T) W X Y Z (T ⊙ₗ W) X Y Z _
    (x.lineator T (W ⋆ X ⋆ Y) Z ≫ x.lineator T W (X ⋆ Y) ▷ Z) (x.lineator T W ((X ⋆ Y) ⋆ Z))
    (x.lineator T (W ⋆ X) (Y ⋆ Z) ≫ x.lineator T W X ▷ (Y ⋆ Z)) (x.lineator T W (X ⋆ Y ⋆ Z)) ?_ ?_ ?_ ?_ ?_
  · rw [Category.assoc, ← x.right_comp, Category.assoc, x.move_left, x.right_comp, x.l_first_assoc]
    rfl
  · rw [Category.assoc, x.move_left]
    rfl
  · exact x.l_second T _ _
  · simp only [x.right_comp, Category.assoc, x.naturality_first, x.move_left_assoc]
    rfl
  · rw [Category.assoc, x.move_left]
    rfl

/-- Balance between the first and second tensor factors. -/
theorem loop_balance₁ (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s) :
    let f := (x.balance T W X ▷ Y) ▷ Z
    f ≫ (x.loop W (T ⊙ₗ X) Y Z).hom = (x.loop (W ⊙ᵣ T) X Y Z).hom ≫ f := by
  dsimp only
  refine x.loop_square (𝟭 _) (W ⊙ᵣ T) X Y Z W (T ⊙ₗ X) Y Z _
    ((x.balance T W (X ⋆ Y) ≫ W ◁ x.lineator T X Y) ▷ Z)
    (x.balance T W ((X ⋆ Y) ⋆ Z) ≫ W ◁ (x.lineator T (X ⋆ Y) Z ≫ x.lineator T X Y ▷ Z))
    (x.balance T W X ▷ (Y ⋆ Z)) (x.balance T W (X ⋆ Y ⋆ Z) ≫ W ◁ x.lineator T X (Y ⋆ Z)) ?_ ?_ ?_ ?_ ?_
  · rw [Functor.id_map, ← x.right_comp, x.move_balance₁, x.right_comp]
  · simp only [Functor.id_map, x.right_comp, x.left_comp, Category.assoc, x.naturality_middle,
      x.move_balance₁_assoc]
  · rw [Functor.id_map, Category.assoc, ← x.left_comp, Category.assoc, x.move_left, x.left_comp,
      x.b_second_assoc]
  · exact x.naturality_first _ _ _
  · exact x.move_balance₁ T W X (Y ⋆ Z)

/-- Balance between the two middle tensor factors. -/
theorem loop_balance₂ (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s) :
    let f := (x.rightLineator T W X ▷ Y ≫ x.balance T (W ⋆ X) Y) ▷ Z
    f ≫ (x.loop W X (T ⊙ₗ Y) Z).hom = (x.loop W (X ⊙ᵣ T) Y Z).hom ≫ f := by
  dsimp only
  refine x.loop_square (𝟭 _) W (X ⊙ᵣ T) Y Z W X (T ⊙ₗ Y) Z _
    ((W ◁ x.balance T X Y) ▷ Z) (W ◁ (x.balance T X Y ▷ Z))
    (x.rightLineator T W X ▷ (Y ⋆ Z) ≫ x.balance T (W ⋆ X) (Y ⋆ Z) ≫ (W ⋆ X) ◁ x.lineator T Y Z)
    (W ◁ (x.balance T X (Y ⋆ Z) ≫ X ◁ x.lineator T Y Z)) ?_ ?_ ?_ ?_ ?_
  · rw [Functor.id_map, ← x.right_comp, Category.assoc, x.move_balance₂, x.right_comp]
  · exact x.naturality_middle _ _ _
  · rw [Functor.id_map, ← x.left_comp, x.move_balance₁, x.left_comp]
  · simp only [Functor.id_map, x.right_comp, Category.assoc, x.move_balance₁, x.naturality_first_assoc]
  · simp only [Functor.id_map, x.left_comp, Category.assoc, x.naturality_last, x.move_balance₂_assoc]

/-- Balance between the third and fourth tensor factors. -/
theorem loop_balance₃ (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s) :
    let f := x.rightLineator T (W ⋆ X) Y ▷ Z ≫ x.balance T ((W ⋆ X) ⋆ Y) Z
    f ≫ (x.loop W X Y (T ⊙ₗ Z)).hom = (x.loop W X (Y ⊙ᵣ T) Z).hom ≫ f := by
  dsimp only
  refine x.loop_square (𝟭 _) W X (Y ⊙ᵣ T) Z W X Y (T ⊙ₗ Z) _
    ((W ◁ x.rightLineator T X Y ≫ x.rightLineator T W (X ⋆ Y)) ▷ Z ≫ x.balance T (W ⋆ X ⋆ Y) Z)
    (W ◁ (x.rightLineator T X Y ▷ Z ≫ x.balance T (X ⋆ Y) Z))
    ((W ⋆ X) ◁ x.balance T Y Z) (W ◁ X ◁ x.balance T Y Z) ?_ ?_ ?_ ?_ ?_
  · rw [Functor.id_map, Category.assoc, x.b_first, ← Category.assoc, ← x.right_comp,
      x.move_right, x.right_comp, Category.assoc]
  · simp only [Functor.id_map, x.right_comp, x.left_comp, Category.assoc, x.move_balance₂,
      x.naturality_middle_assoc]
  · rw [Functor.id_map, ← x.left_comp, Category.assoc, x.move_balance₂, x.left_comp]
  · rw [Functor.id_map, Category.assoc, x.move_balance₂]
  · exact x.naturality_last _ _ _

end CatLib.BrauerPicard.PreSimplex
