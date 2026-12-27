/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:11:06 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardWhiskering

/-!
# Pentagon loops over an ordered set of vertices

The path comparison follows TensorReassociation.GradedStructure.loop_square
with each side in its own category of intervals.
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

variable (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s)
/-- The three forward edges of the pentagon. -/
def longPath : (((W ⋆ X) ⋆ Y) ⋆ Z) ⟶ (W ⋆ X ⋆ Y ⋆ Z) :=
  x.α W X Y ▷ Z ≫ x.α W (X ⋆ Y) Z ≫ W ◁ x.α X Y Z

/-- The two forward edges of the pentagon. -/
def shortPath : (((W ⋆ X) ⋆ Y) ⋆ Z) ⟶ (W ⋆ X ⋆ Y ⋆ Z) :=
  x.α (W ⋆ X) Y Z ≫ x.α W X (Y ⋆ Z)


instance iso_α (a : x.Obj p) (b : x.Obj q) (c : x.Obj r) : IsIso (x.α a b c) :=
  inferInstanceAs (IsIso ((x.tetrahedron p q r).val.hom.app (a,b,c)))

instance iso_right {a a' : x.Obj p} (f : a ⟶ a') [IsIso f] (b : x.Obj q) :
    IsIso (f ▷ b) := inferInstanceAs (IsIso (((x.triangle p q).tensor.obj.first b).map f))

instance iso_left (a : x.Obj p) {b b' : x.Obj q} (f : b ⟶ b') [IsIso f] :
    IsIso (a ◁ f) := inferInstanceAs (IsIso (((x.triangle p q).tensor.obj.second a).map f))

instance iso_longPath : IsIso (x.longPath W X Y Z) := by unfold longPath; infer_instance
instance iso_shortPath : IsIso (x.shortPath W X Y Z) := by unfold shortPath; infer_instance

/-- Follow the long path and undo the short one. The result is an
automorphism of the left-associated tensor, without any scalar assumption. -/
def loop : (((W ⋆ X) ⋆ Y) ⋆ Z) ≅ (((W ⋆ X) ⋆ Y) ⋆ Z) := by
  exact asIso (x.longPath W X Y Z) ≪≫ (asIso (x.shortPath W X Y Z)).symm

@[reassoc] theorem loop_shortPath :
    (x.loop W X Y Z).hom ≫ x.shortPath W X Y Z = x.longPath W X Y Z := by
  change (x.longPath W X Y Z ≫ inv (x.shortPath W X Y Z)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Five commuting squares imply that the pentagon automorphisms
intertwine. The comparison on the source vertex need not be invertible. -/
theorem loop_square (F : x.Obj (((p.trans q).trans r).trans s) ⥤
    x.Obj (((p.trans q).trans r).trans s)) (W : x.Obj p) (X : x.Obj q)
    (Y : x.Obj r) (Z : x.Obj s) (W' : x.Obj p) (X' : x.Obj q) (Y' : x.Obj r) (Z' : x.Obj s)
    (s : F.obj (((W ⋆ X) ⋆ Y) ⋆ Z) ⟶ (((W' ⋆ X') ⋆ Y') ⋆ Z'))
    (p : F.obj ((W ⋆ X ⋆ Y) ⋆ Z) ⟶ ((W' ⋆ X' ⋆ Y') ⋆ Z'))
    (q : F.obj (W ⋆ (X ⋆ Y) ⋆ Z) ⟶ (W' ⋆ (X' ⋆ Y') ⋆ Z'))
    (u : F.obj ((W ⋆ X) ⋆ Y ⋆ Z) ⟶ ((W' ⋆ X') ⋆ Y' ⋆ Z'))
    (t : F.obj (W ⋆ X ⋆ Y ⋆ Z) ⟶ (W' ⋆ X' ⋆ Y' ⋆ Z'))
    (e₁ : s ≫ x.α W' X' Y' ▷ Z' = F.map (x.α W X Y ▷ Z) ≫ p)
    (e₂ : p ≫ x.α W' (X' ⋆ Y') Z' = F.map (x.α W (X ⋆ Y) Z) ≫ q)
    (e₃ : q ≫ W' ◁ x.α X' Y' Z' = F.map (W ◁ x.α X Y Z) ≫ t)
    (e₄ : s ≫ x.α (W' ⋆ X') Y' Z' = F.map (x.α (W ⋆ X) Y Z) ≫ u)
    (e₅ : u ≫ x.α W' X' (Y' ⋆ Z') = F.map (x.α W X (Y ⋆ Z)) ≫ t) :
    s ≫ (x.loop W' X' Y' Z').hom = F.map (x.loop W X Y Z).hom ≫ s := by
  have l : s ≫ x.longPath W' X' Y' Z' = F.map (x.longPath W X Y Z) ≫ t := by
    simp only [longPath, F.map_comp, Category.assoc, reassoc_of% e₁, reassoc_of% e₂, e₃]
  have r : s ≫ x.shortPath W' X' Y' Z' = F.map (x.shortPath W X Y Z) ≫ t := by
    simp only [shortPath, F.map_comp, Category.assoc, reassoc_of% e₄, e₅]
  apply (cancel_mono (x.shortPath W' X' Y' Z')).mp
  rw [Category.assoc, loop_shortPath, l, Category.assoc, r, ← Category.assoc,
    ← F.map_comp, loop_shortPath]

/-- Ordinary naturality of the pentagon automorphism in all four variables. -/
theorem loop_naturality {W W' : x.Obj p} {X X' : x.Obj q} {Y Y' : x.Obj r} {Z Z' : x.Obj s} (f : W ⟶ W') (g : X ⟶ X')
    (h : Y ⟶ Y') (i : Z ⟶ Z') :
    x.map (x.map (x.map f g) h) i ≫ (x.loop W' X' Y' Z').hom =
      (x.loop W X Y Z).hom ≫ x.map (x.map (x.map f g) h) i := by
  refine x.loop_square (𝟭 _) W X Y Z W' X' Y' Z' _
    (x.map (x.map f (x.map g h)) i) (x.map f (x.map (x.map g h) i))
    (x.map (x.map f g) (x.map h i)) (x.map f (x.map g (x.map h i)))
    ?_ (x.naturality f (x.map g h) i) ?_ (x.naturality (x.map f g) h i) (x.naturality f g (x.map h i))
  · simp only [Functor.id_map, right, x.map_comp, Category.comp_id, Category.id_comp, x.naturality]
  · simp only [Functor.id_map, left, x.map_comp, Category.comp_id, Category.id_comp, x.naturality]

end CatLib.BrauerPicard.PreSimplex
