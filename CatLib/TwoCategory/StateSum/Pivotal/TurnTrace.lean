/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:51:21 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Twist

/-! # Rotating traces along object duality

For an arrow `f : X ⟶ Y` the object mate reverses horizontal composition.
This argument needs its action on `End(X)`, the two cusp and product
comparisons at `𝟙 X` and `f ≫ f*`, and the open ribbon law.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Ambi
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {X Y A D : B} {f : X ⟶ Y}
    (a : Ambi f) (T : (X ⟶ X) ⥤ (A ⟶ A)) (i : T.obj (𝟙 X) ≅ 𝟙 A)
    {p : D ⟶ A} {r : A ⟶ D} (m : T.obj (f ≫ a.star) ≅ r ≫ p)

/-- Transport the unit `𝟙 X ⟶ f ≫ f*` across the identity and product comparisons. -/
def turnCup : 𝟙 A ⟶ r ≫ p := i.inv ≫ T.map a.out.unit ≫ m.hom

/-- Transport the counit `f ≫ f* ⟶ 𝟙 X` in the opposite direction. -/
def turnCap : r ≫ p ⟶ 𝟙 A := m.inv ≫ T.map a.back.counit ≫ i.hom

/-- Coupons transported through a product comparison remain between the
transported bends. -/
theorem turn_trace (u : f ⟶ f) (v : p ⟶ p)
    (nat : T.map (u ▷ a.star) ≫ m.hom = m.hom ≫ r ◁ v) :
    i.inv ≫ T.map (a.left u) ≫ i.hom =
      a.turnCup T i m ≫ r ◁ v ≫ a.turnCap T i m := by
  simp only [left, turnCup, turnCap, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% nat, Iso.hom_inv_id_assoc]

/-- The circular wrinkle computation for a single coupon. The
hypothesis involves only the two open twists. -/
theorem turn_trace_of_cancel (b : Ambi p)
    (h : b.over (a.turnCup T i m) ≫ b.under (a.turnCap T i m) = 𝟙 b.star)
    (u : f ⟶ f) (v : p ⟶ p)
    (nat : T.map (u ▷ a.star) ≫ m.hom = m.hom ≫ r ◁ v) :
    b.right v = i.inv ≫ T.map (a.left u) ≫ i.hom :=
  (b.right_of_twists _ _ h v).symm.trans (a.turn_trace T i m u v nat).symm

end CatLib.TwoCategory.StateSum.Ambi
