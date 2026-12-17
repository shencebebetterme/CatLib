/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:19:14 +08:00
-/
module

public import CatLib.TensorCategory.Cactus
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Ribbon.FullSubcategory

/-! # Dual closure of the braided subcategory of a cactus crossing

For a good object, crossing its right dual past another object is forced by
naturality at the evaluation map and the reverse hexagon. The resulting
mate is the crossing of the dual in the Drinfeld center.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cactus
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (c : Cactus C)
  {X D : C}

theorem tensor_right (h : c.good X) (Y Z : C) :
    (c.σ (Y ⊗ X) Z).hom =
      (α_ Y X Z).hom ≫ Y ◁ (c.σ X Z).hom ≫ (α_ Y Z X).inv ≫
        (c.σ Y Z).hom ▷ X ≫ (α_ Z Y X).hom := by
  apply (cancel_epi (α_ Y X Z).inv).mp
  apply (cancel_mono (α_ Z Y X).inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
    (c.good_iff_reverse_right X).mp h Y Z]

section Pairing
variable [ExactPairing X D]

/-- The crossing on a paired object agrees with the central mate. -/
theorem crossing_dual (h : c.good X) (Z : C) :
    (c.σ D Z).hom = dualCrossing (X := X) (D := D) (c.central h).2 Z := by
  have e := c.naturality_left (ε_ X D) Z
  rw [c.unit, c.tensor_right h] at e
  have d := dualCrossing_cap_central (X := X) (D := D) (c.central h).2 Z
  have f := e.symm.trans d
  simp only [Category.assoc, cancel_epi, central] at f
  apply (tensorRightHomEquiv (D ⊗ Z) X D Z).symm.injective
  change (c.σ D Z).hom ▷ X ≫ (α_ Z D X).hom ≫ Z ◁ ε_ X D ≫ (ρ_ Z).hom =
    dualCrossing (X := X) (D := D) (c.central h).2 Z ▷ X ≫ (α_ Z D X).hom ≫
      Z ◁ ε_ X D ≫ (ρ_ Z).hom
  simpa only [Category.assoc, central] using congrArg (fun f => f ≫ (ρ_ Z).hom) f

/-- The first hexagon passes to any chosen right dual. -/
theorem good_of_pairing (h : c.good X) : c.good D := by
  rw [good_iff_monoidal]
  intro Y Z
  simp only [c.crossing_dual (D := D) h]
  exact dualCrossing_monoidal (X := X) (D := D) (c.central h).2 Y Z

end Pairing

variable [RigidCategory C]

theorem good_rightDual (h : c.good X) : c.good (Xᘁ : C) :=
  c.good_of_pairing h

theorem good_leftDual (h : c.good X) : c.good (ᘁX : C) := by
  let := centerRightRigid (C := C)
  let Z := c.central h
  let := BraidedCategory.exactPairing_swap Z (Zᘁ : Center C)
  let p : ExactPairing (Xᘁ : C) X := mapExactPairing (Center.forget C) (Zᘁ) Z
  let e : (ᘁX : C) ≅ (Xᘁ : C) := leftDualIso (LeftRigidCategory.leftDual X).exact p
  exact c.good.prop_of_mono e.hom (c.good_rightDual h)

/-- Both chosen duals and both pairing maps agree with those of the ambient category. -/
instance rigid : RigidCategory c.good.FullSubcategory :=
  FullRibbonSubcategory.rigid c.good fun h => ⟨c.good_leftDual h, c.good_rightDual h⟩

end CatLib.Cactus
