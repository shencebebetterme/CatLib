/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:24:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeDifference
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor

/-! # Tensor products and exchanges of relative half-braidings -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHalfBraiding
open CategoryTheory MonoidalCategory BraidedCategory Category
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : D ⥤ C} [F.Monoidal] [F.Full] [F.Faithful] {X Y : C}
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

omit [F.Full] [F.Faithful] in
theorem tensor_change (a b : RelativeHalfBraiding F X) (c d : RelativeHalfBraiding F Y)
    (V : D) (p q : V ⟶ V)
    (hx : (a.β V).hom ≫ F.map p ▷ X = (b.β V).hom)
    (hy : (c.β V).hom ≫ F.map q ▷ Y = (d.β V).hom) :
    ((b.tensor d).β V).hom = ((a.tensor c).β V).hom ≫ F.map (q ≫ p) ▷ (X ⊗ Y) := by
  simp only [tensor,crossProduct,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,assoc]
  rw [← hx,← hy,whiskerLeft_comp,assoc (X ◁ _),associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,← assoc (X ◁ F.map q),a.naturality,assoc (a.β V).hom,
    ← comp_whiskerRight,← F.map_comp,comp_whiskerRight,assoc,associator_naturality_left]

variable [(tensorRight X).Full] [(tensorRight X).Faithful]
  [(tensorRight Y).Full] [(tensorRight Y).Faithful]

theorem tensor_difference (a b : RelativeHalfBraiding F X) (c d : RelativeHalfBraiding F Y)
    (V : D) :
    ((b.tensor d).β V).hom = ((a.tensor c).β V).hom ≫
      F.map ((c.difference d).hom.app V ≫ (a.difference b).hom.app V) ▷ (X ⊗ Y) :=
  tensor_change a b c d V _ _ (a.difference_spec b V) (c.difference_spec d V)

variable [BraidedCategory C]

abbrev fromBraiding (F : D ⥤ C) [F.Monoidal] (Z : C) : RelativeHalfBraiding F Z :=
  ((RelativeCenter.positive F).obj Z).2

theorem tensor_braiding (b : RelativeHalfBraiding F X) (d : RelativeHalfBraiding F Y)
    (V : D) :
    ((b.tensor d).β V).hom = (β_ (X ⊗ Y) (F.obj V)).hom ≫
      F.map (((fromBraiding F Y).difference d).hom.app V ≫
        ((fromBraiding F X).difference b).hom.app V) ▷ (X ⊗ Y) := by
  rw [braiding_tensor_left_hom]
  exact tensor_difference (fromBraiding F X) b (fromBraiding F Y) d V

/-- An ambient braiding intertwines the tensor half-braidings of
two invertible objects, for arbitrary relative central structures. -/
theorem exchange (b : RelativeHalfBraiding F X) (d : RelativeHalfBraiding F Y) (V : D) :
    (β_ X Y).hom ▷ F.obj V ≫ ((d.tensor b).β V).hom =
      ((b.tensor d).β V).hom ≫ F.obj V ◁ (β_ X Y).hom := by
  let p := ((fromBraiding F X).difference b).hom
  let q := ((fromBraiding F Y).difference d).hom
  have swap : p.app V ≫ q.app V = q.app V ≫ p.app V := q.naturality (p.app V)
  rw [tensor_braiding,tensor_braiding,braiding_naturality_left_assoc,swap,
    assoc,whisker_exchange]
  rfl

end CatLib.RelativeHalfBraiding
