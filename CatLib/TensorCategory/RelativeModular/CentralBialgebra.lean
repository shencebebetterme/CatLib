/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:16:30 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.CentralCoalgebra

/-! # The bimonad of a central bialgebra -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

structure Bialgebra (H : C) [MonObj H] [ComonObj H] extends Central H where
  one (X : C) : X ◁ η[H] ≫ (s X).hom = unitCross X ≫ η[H] ▷ X
  mul (X : C) : X ◁ μ[H] ≫ (s X).hom = twice (s X).hom ≫ μ[H] ▷ X
  one_comul : η[H] ≫ Δ[H] = (λ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H])
  mul_comul : μ[H] ≫ Δ[H] =
    (Δ[H] ⊗ₘ Δ[H]) ≫ cross H (s H).hom H ≫ (μ[H] ⊗ₘ μ[H])
  one_counit : η[H] ≫ ε[H] = 𝟙 _
  mul_counit : μ[H] ≫ ε[H] = (ε[H] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom

namespace Bialgebra
variable {H : C} [MonObj H] [ComonObj H] (r : Bialgebra H)

def augmentation : Mon.mk H ⟶ Mon.trivial C :=
  Mon.Hom.mk' ε[H] r.one_counit r.mul_counit

theorem unit_tensor (X Y : C) :
    ((ρ_ _).inv ≫ (X ⊗ Y) ◁ η[H]) ≫ r.split X Y =
      ((ρ_ X).inv ≫ X ◁ η[H]) ⊗ₘ ((ρ_ Y).inv ≫ Y ◁ η[H]) := by
  rw [Central.split,assoc,← whiskerLeft_comp_assoc,r.one_comul,whiskerLeft_comp,assoc,
    cross_right X Y η[H] η[H] (r.one Y),← tensorHom_comp_tensorHom]
  unfold cross unitCross
  monoidal

theorem product_tensor (X Y : C) :
    ((α_ _ _ _).hom ≫ (X ⊗ Y) ◁ μ[H]) ≫ r.split X Y =
      r.split X Y ▷ H ≫ r.split (X ⊗ H) (Y ⊗ H) ≫
        (((α_ X H H).hom ≫ X ◁ μ[H]) ⊗ₘ ((α_ Y H H).hom ≫ Y ◁ μ[H])) := by
  unfold Central.split
  rw [assoc,← whiskerLeft_comp_assoc,r.mul_comul,whiskerLeft_comp,whiskerLeft_comp,
    assoc,assoc,cross_right X Y μ[H] μ[H] (r.mul Y),comp_whiskerRight,assoc,assoc,
    ← whisker_exchange_assoc,← tensorHom_comp_tensorHom,
    columns_assoc (fun W => (r.s W).hom) r.tensor]
  rw [MonoidalCategory.tensorHom_def Δ[H]]
  monoidal

include r in
theorem product_unit :
    ((α_ (𝟙_ C) H H).hom ≫ (𝟙_ C) ◁ μ[H]) ≫ (𝟙_ C) ◁ ε[H] ≫ (ρ_ (𝟙_ C)).hom =
      ((𝟙_ C) ◁ ε[H] ≫ (ρ_ (𝟙_ C)).hom) ▷ H ≫ (𝟙_ C) ◁ ε[H] ≫ (ρ_ (𝟙_ C)).hom := by
  rw [assoc,← whiskerLeft_comp_assoc,r.mul_counit,MonoidalCategory.tensorHom_def]
  monoidal

@[instance_reducible] def bimonad : IsBimonad (rightModuleMonad H) where
  toOplaxMonoidal := r.oplax
  unit_tensor := r.unit_tensor
  mul_tensor := r.product_tensor
  mul_one := r.product_unit
  unit_one := by
    change ((ρ_ _).inv ≫ (𝟙_ C) ◁ η[H]) ≫ (𝟙_ C) ◁ ε[H] ≫ (ρ_ (𝟙_ C)).hom = _
    rw [assoc,← whiskerLeft_comp_assoc,r.one_counit,whiskerLeft_id,id_comp,Iso.inv_hom_id]
    rfl

end Bialgebra
end CatLib.CentralHopf
