/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:24:11 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.BraidedAntipode
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-! # Left modules as right modules with reversed tensor order -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

open MonoidalOpposite BraidedCategory
open scoped HopfObj

theorem cross_rev (X Y H Z : C) (b : Y ⊗ H ⟶ H ⊗ Y) :
    cross (mop Z) b.mop (mop X) = (cross X b Z).mop := by
  apply Quiver.Hom.unmop_inj
  change (α_ (X ⊗ Y) H Z).inv ≫ (α_ X Y H).hom ▷ Z ≫ (X ◁ b) ▷ Z ≫
    (α_ X H Y).inv ▷ Z ≫ (α_ (X ⊗ H) Y Z).hom = _
  change _ = cross X b Z
  unfold cross
  monoidal

scoped instance reverseComon (H : C) [ComonObj H] : ComonObj (mop H) where
  counit := ε[H].mop
  comul := Δ[H].mop
  counit_comul := Quiver.Hom.unmop_inj (ComonObj.comul_counit H)
  comul_counit := Quiver.Hom.unmop_inj (ComonObj.counit_comul H)
  comul_assoc := by
    apply Quiver.Hom.unmop_inj
    change Δ[H] ≫ Δ[H] ▷ H = Δ[H] ≫ H ◁ Δ[H] ≫ (α_ H H H).inv
    rw [ComonObj.comul_assoc_assoc,Iso.hom_inv_id,comp_id]

variable [BraidedCategory C] (H : C) [HopfObj H]

@[instance_reducible] def reverseHopf : HopfObj (mop H) where
  antipode := 𝒮[H].mop
  antipode_left := Quiver.Hom.unmop_inj (HopfObj.antipode_right H)
  antipode_right := Quiver.Hom.unmop_inj (HopfObj.antipode_left H)
  one_counit := Quiver.Hom.unmop_inj (BimonObj.one_counit H)
  one_comul := by
    apply Quiver.Hom.unmop_inj
    change η[H] ≫ Δ[H] = (ρ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H])
    rw [Bimon.one_comul]
    monoidal
  mul_counit := by
    apply Quiver.Hom.unmop_inj
    change μ[H] ≫ ε[H] = (ε[H] ⊗ₘ ε[H]) ≫ (ρ_ (𝟙_ C)).hom
    rw [Bimon.mul_counit]
    monoidal
  mul_comul := by
    change _ = _ ≫ cross (mop H) (β_ H H).hom.mop (mop H) ≫ _
    rw [cross_rev]
    exact Quiver.Hom.unmop_inj (BimonObj.mul_comul H)

def leftData : Data (mop H) :=
  letI := reverseHopf H
  braided (mop H)

end CatLib.CentralHopf
