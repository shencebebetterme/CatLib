/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:55:02 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.TurnTrace

/-! # Turning the opposite planar trace

The other triangle of the bent strands identifies the cap of the
second orientation. Both trace identities use the same ribbon law.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Ambi
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {X Y : B} {p : X ⟶ Y} {r : Y ⟶ X}
    (a : Ambi p) {U : 𝟙 Y ⟶ r ≫ p} {K : p ≫ r ⟶ 𝟙 X}

/-- Undo the cap on the other side of the crossing using the
triangle `p ◁ U` followed by `K ▷ p`. -/
theorem over_cap (zig : rightZigzag U K = (ρ_ p).hom ≫ (λ_ p).inv) :
    p ◁ a.over U ≫ K = a.back.counit := by
  apply a.back.homEquiv₂.injective
  rw [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.Adjunction.homEquiv₂_apply]
  calc
    _ = (ρ_ p).inv ≫ rightZigzag U K := by
      conv_rhs => rw [← a.unit_over U]
      simp only [rightZigzag, bicategoricalComp]
      bicategory
    _ = (ρ_ p).inv ≫ rightZigzag a.back.unit a.back.counit := by
      rw [zig, a.back.right_triangle]
    _ = _ := by simp only [rightZigzag, bicategoricalComp]; bicategory

variable {a} {b : Ambi r} {V : 𝟙 X ⟶ p ≫ r}

/-- Rotate a coupon closed on the other side. -/
theorem Ribbon.left (h : a.Ribbon U b V)
    (zig : rightZigzag U K = (ρ_ p).hom ≫ (λ_ p).inv) (v : p ⟶ p) :
    V ≫ v ▷ r ≫ K = a.left v := by
  rw [← h.unit, Category.assoc, whisker_exchange_assoc, a.over_cap zig]
  rfl

end CatLib.TwoCategory.StateSum.Ambi
