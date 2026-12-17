/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:58:57 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.BentAdjunction
public import CatLib.TwoCategory.StateSum.Pivotal.MateProductLeft
public import CatLib.TwoCategory.StateSum.Pivotal.MateProductRight

/-! # Object-duality coherence transports both zigzags

The object mate reverses the order of a pair of strands. Its two
naturality laws come from the explicit interchange pastings. Here the
unit and associativity constraints for that comparison transport
arbitrary adjunctions, so the two triangles of a bent strand follow
without any requirement on the twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (S : Surface G) {X Y Z W : B}

/-- The cusp comparison `(𝟙 X)# ≅ 𝟙 (X#)`. -/
abbrev sharpId (X : B) := objectMate_id (S.positive X)

/-- The product comparison `(f ≫ g)# ≅ g# ≫ f#`. -/
abbrev sharpComp (f : X ⟶ Y) (g : Y ⟶ Z) :=
  objectMate_comp (S.positive X) (S.positive Y) (S.positive Z) f g

/-- The two unitor equations and the associator equation of a
contravariant pseudofunctor, for the concrete fold and crossing maps. -/
structure MateCoherence : Prop where
  left {X Y : B} (f : X ⟶ Y) :
    (S.sharp X Y).map (λ_ f).hom =
      (S.sharpComp (𝟙 X) f).hom ≫ (S.sharp X Y).obj f ◁ (S.sharpId X).hom ≫ (ρ_ _).hom
  right {X Y : B} (f : X ⟶ Y) :
    (S.sharp X Y).map (ρ_ f).hom =
      (S.sharpComp f (𝟙 Y)).hom ≫ (S.sharpId Y).hom ▷ (S.sharp X Y).obj f ≫ (λ_ _).hom
  assoc {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (S.sharp X W).map (α_ f g h).hom =
      (S.sharpComp (f ≫ g) h).hom ≫ (S.sharp Z W).obj h ◁ (S.sharpComp f g).hom ≫
        (α_ ((S.sharp Z W).obj h) ((S.sharp Y Z).obj g) ((S.sharp X Y).obj f)).inv ≫
          (S.sharpComp g h).inv ▷ (S.sharp X Y).obj f ≫
          (S.sharpComp f (g ≫ h)).inv

variable {S}

theorem sharp_right (S : Surface G) (f : X ⟶ Y) {g g' : Y ⟶ Z} (v : g ⟶ g') :
    (S.sharp X Z).map (f ◁ v) =
      (S.sharpComp f g).hom ≫ (S.sharp Y Z).map v ▷ (S.sharp X Y).obj f ≫
        (S.sharpComp f g').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact objectMate_comp_right _ _ _ f v

theorem sharp_left (S : Surface G) {f f' : X ⟶ Y} (u : f ⟶ f') (g : Y ⟶ Z) :
    (S.sharp X Z).map (u ▷ g) =
      (S.sharpComp f g).hom ≫ (S.sharp Y Z).obj g ◁ (S.sharp X Y).map u ≫
        (S.sharpComp f' g).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact objectMate_comp_left _ _ _ u g

namespace MateCoherence
variable (c : S.MateCoherence)

include c

theorem left_inv (f : X ⟶ Y) :
    (S.sharp X Y).map (λ_ f).inv =
      (ρ_ ((S.sharp X Y).obj f)).inv ≫ (S.sharp X Y).obj f ◁ (S.sharpId X).inv ≫
        (S.sharpComp (𝟙 X) f).inv := by
  apply (cancel_epi ((S.sharp X Y).map (λ_ f).hom)).mp
  rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, c.left]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_hom_inv_assoc]

theorem right_inv (f : X ⟶ Y) :
    (S.sharp X Y).map (ρ_ f).inv =
      (λ_ ((S.sharp X Y).obj f)).inv ≫ (S.sharpId Y).inv ▷ (S.sharp X Y).obj f ≫
        (S.sharpComp f (𝟙 Y)).inv := by
  apply (cancel_epi ((S.sharp X Y).map (ρ_ f).hom)).mp
  rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, c.right]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, hom_inv_whiskerRight_assoc]

theorem assoc_inv (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (S.sharp X W).map (α_ f g h).inv =
      (S.sharpComp f (g ≫ h)).hom ≫ (S.sharpComp g h).hom ▷ (S.sharp X Y).obj f ≫
        (α_ ((S.sharp Z W).obj h) ((S.sharp Y Z).obj g) ((S.sharp X Y).obj f)).hom ≫
          (S.sharp Z W).obj h ◁ (S.sharpComp f g).inv ≫
          (S.sharpComp (f ≫ g) h).inv := by
  apply (cancel_epi ((S.sharp X W).map (α_ f g h).hom)).mp
  rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, c.assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc]

omit c [Strict B] in
private theorem zig_left {f : X ⟶ Y} {g : Y ⟶ X} (u : 𝟙 X ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 Y) :
    leftZigzag u v = u ▷ f ≫ (α_ f g f).hom ≫ f ◁ v := by
  unfold leftZigzag
  bicategory

omit c [Strict B] in
private theorem zig_right {f : X ⟶ Y} {g : Y ⟶ X} (u : 𝟙 X ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 Y) :
    rightZigzag u v = g ◁ u ≫ (α_ g f g).inv ≫ v ▷ g := by
  unfold rightZigzag
  bicategory

/-- The left triangle of `a.out` becomes the right triangle for its bent strand. -/
theorem right_zigzag {f : X ⟶ Y} (a : Ambi f) :
    rightZigzag (S.cup a) (S.cap a.flip) =
      (ρ_ ((S.sharp X Y).obj f)).hom ≫ (λ_ _).inv := by
  calc
    _ = (S.sharp X Y).obj f ◁ (S.sharpId X).inv ≫ (S.sharpComp (𝟙 X) f).inv ≫
          (S.sharp X Y).map (leftZigzag a.out.unit a.out.counit) ≫
          (S.sharpComp f (𝟙 Y)).hom ≫ (S.sharpId Y).hom ▷ (S.sharp X Y).obj f := by
      simp only [zig_left, zig_right, c.assoc, sharp_left, sharp_right,
        cup, cap, Ambi.turnCup, Ambi.turnCap, Ambi.flip, sharpComp, sharpId,
        Functor.map_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
        Iso.inv_hom_id_assoc]
    _ = _ := by
      simp only [Bicategory.Adjunction.left_triangle, Functor.map_comp, Category.assoc,
        Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight,
        Category.comp_id, c.left, c.right_inv]

/-- The right triangle of `a.back` becomes the left triangle for its bent strand. -/
theorem left_zigzag {f : X ⟶ Y} (a : Ambi f) :
    leftZigzag (S.cup a.flip) (S.cap a) =
      (λ_ ((S.sharp X Y).obj f)).hom ≫ (ρ_ _).inv := by
  calc
    _ = (S.sharpId Y).inv ▷ (S.sharp X Y).obj f ≫ (S.sharpComp f (𝟙 Y)).inv ≫
          (S.sharp X Y).map (rightZigzag a.back.unit a.back.counit) ≫
          (S.sharpComp (𝟙 X) f).hom ≫ (S.sharp X Y).obj f ◁ (S.sharpId X).hom := by
      simp only [zig_left, zig_right, c.assoc_inv, sharp_left, sharp_right,
        cup, cap, Ambi.turnCup, Ambi.turnCap, Ambi.flip, sharpComp, sharpId,
        Functor.map_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
        Iso.inv_hom_id_assoc]
    _ = _ := by
      simp only [Bicategory.Adjunction.right_triangle, Functor.map_comp, Category.assoc,
        Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom,
        Category.comp_id, c.right, c.left_inv]

/-- Coherence supplies both triangle identities needed for the ribbon comparison. -/
theorem triangles : S.BentTriangles where
  left f := c.left_zigzag (S.planar.dual f)
  right f := c.right_zigzag (S.planar.dual f)

end MateCoherence
end CatLib.TwoCategory.StateSum.Surface
