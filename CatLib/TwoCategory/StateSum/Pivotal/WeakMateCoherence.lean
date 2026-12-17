/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:23:30 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WeakMateRight
public import CatLib.TwoCategory.StateSum.Pivotal.WeakRibbon

/-! # Transport of adjunctions by a coherent loop mate

The two unitor equations and the associator equation transport the
right triangle of an adjunction to the left triangle of its mate.
The naturality of both factors follows from the cap construction.
Consequently the open ribbon equation suffices for the remaining
pivotal law on loops.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {T : B × B ⥤ᵖ B} {I X : B}

namespace LoopDual
variable (d : LoopDual T I X)

/-- Unitors and associativity of the product-reversing loop mate. -/
structure MateCoherence : Prop where
  left (f : X ⟶ X) :
    d.mate.map (λ_ f).hom =
      (d.pair (𝟙 X) f).hom ≫ d.mate.obj f ◁ d.unit.hom ≫ (ρ_ _).hom
  right (f : X ⟶ X) :
    d.mate.map (ρ_ f).hom =
      (d.pair f (𝟙 X)).hom ≫ d.unit.hom ▷ d.mate.obj f ≫ (λ_ _).hom
  assoc (f g h : X ⟶ X) :
    d.mate.map (α_ f g h).hom =
      (d.pair (f ≫ g) h).hom ≫ d.mate.obj h ◁ (d.pair f g).hom ≫
        (α_ (d.mate.obj h) (d.mate.obj g) (d.mate.obj f)).inv ≫
          (d.pair g h).inv ▷ d.mate.obj f ≫ (d.pair f (g ≫ h)).inv

/-- The open ribbon equation in adjoint coordinates at a dual pair. -/
def Ribbon (P : Planar B) : Prop :=
  ∀ f : X ⟶ X, (P.dual (d.mate.obj f)).Ribbon (d.cup (P.dual f))
    (P.dual (d.mate.obj (P.dual f).star)) (d.cup (P.dual f).flip)

/-- The mate of a right whiskering is a left whiskering in the reversed product. -/
theorem mate_whisker_right {f f' : X ⟶ X} (u : f ⟶ f') (g : X ⟶ X) :
    d.mate.map (u ▷ g) =
      (d.pair f g).hom ≫ d.mate.obj g ◁ d.mate.map u ≫ (d.pair f' g).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact d.natural u g

/-- The mate of a left whiskering is a right whiskering in the reversed product. -/
theorem mate_whisker_left (f : X ⟶ X) {g g' : X ⟶ X} (v : g ⟶ g') :
    d.mate.map (f ◁ v) =
      (d.pair f g).hom ≫ d.mate.map v ▷ d.mate.obj f ≫ (d.pair f g').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact d.natural_right f v

namespace MateCoherence

private theorem zig_left {f g : X ⟶ X} (u : 𝟙 X ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 X) :
    leftZigzag u v = u ▷ f ≫ (α_ f g f).hom ≫ f ◁ v := by
  unfold leftZigzag
  bicategory

private theorem zig_right {f g : X ⟶ X} (u : 𝟙 X ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 X) :
    rightZigzag u v = g ◁ u ≫ (α_ g f g).inv ≫ v ▷ g := by
  unfold rightZigzag
  bicategory

variable {d} (c : d.MateCoherence)
include c

theorem left_inv (f : X ⟶ X) :
    d.mate.map (λ_ f).inv =
      (ρ_ (d.mate.obj f)).inv ≫ d.mate.obj f ◁ d.unit.inv ≫ (d.pair (𝟙 X) f).inv := by
  apply (cancel_epi (d.mate.map (λ_ f).hom)).mp
  rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, c.left]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_hom_inv_assoc]

theorem assoc_inv (f g h : X ⟶ X) :
    d.mate.map (α_ f g h).inv =
      (d.pair f (g ≫ h)).hom ≫ (d.pair g h).hom ▷ d.mate.obj f ≫
        (α_ (d.mate.obj h) (d.mate.obj g) (d.mate.obj f)).hom ≫
          d.mate.obj h ◁ (d.pair f g).inv ≫ (d.pair (f ≫ g) h).inv := by
  apply (cancel_epi (d.mate.map (α_ f g h).hom)).mp
  rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, c.assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc]

/-- The right triangle of the reverse adjunction becomes the left triangle at the mate. -/
theorem left_zigzag {f : X ⟶ X} (a : Ambi f) :
    leftZigzag (d.cup a.flip) (d.cap a) =
      (λ_ (d.mate.obj f)).hom ≫ (ρ_ _).inv := by
  calc
    _ = d.unit.inv ▷ d.mate.obj f ≫ (d.pair f (𝟙 X)).inv ≫
          d.mate.map (rightZigzag a.back.unit a.back.counit) ≫
          (d.pair (𝟙 X) f).hom ≫ d.mate.obj f ◁ d.unit.hom := by
      simp only [zig_left, zig_right, c.assoc_inv, mate_whisker_right, mate_whisker_left,
        cup, cap, Ambi.turnCup, Ambi.turnCap, Ambi.flip, Functor.map_comp,
        Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.inv_hom_id_assoc]
    _ = _ := by
      simp only [Bicategory.Adjunction.right_triangle, Functor.map_comp, Category.assoc,
        Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom,
        Category.comp_id, c.right, c.left_inv]

/-- Coherence supplies the bent triangle independently of the ribbon equation. -/
theorem openRibbon {P : Planar B} (r : d.Ribbon P) : d.OpenRibbon P where
  triangle f := c.left_zigzag (P.dual f)
  ribbon := r

end MateCoherence
end LoopDual

/-- Assemble loop pivotal data from coherent mates and the open ribbon equation. -/
def LoopPivotal.ofCoherent (planar : Planar B) (compatible : Compatible planar)
    (right : ∀ D : B, Preserves planar ((sectL B D).toPseudofunctor.comp T))
    (left : ∀ X : B, Preserves planar ((sectR X B).toPseudofunctor.comp T))
    (fold : ∀ X : B, LoopDual T I X)
    (mates : ∀ X : B, (fold X).MateCoherence)
    (ribbon : ∀ X : B, (fold X).Ribbon planar) : LoopPivotal T I where
  planar := planar
  compatible := compatible
  right := right
  left := left
  fold := fold
  ribbon X := (mates X).openRibbon (ribbon X)

end CatLib.TwoCategory.StateSum
