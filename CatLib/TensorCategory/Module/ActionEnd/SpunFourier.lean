/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:05:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.TwistProduct

/-! # The Fourier transform of a strand carrying a twist -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "u" => twistElement k C r
local notation "θ" => r.θ.hom.app

local notation "m" => multiply k C


theorem inverse_slide (D X : C) :
    D ◁ p X ≫ (α_ _ _ _).inv ≫ (b D).inv ▷ X ≫ (α_ _ _ _).hom =
    (β_ D X).hom ≫ p X ▷ D ≫ (α_ _ _ _).hom ≫ A ◁ (β_ X D).hom := by
  apply (cancel_epi (β_ D X).inv).mp
  rw [Iso.inv_hom_id_assoc,← assoc,← insert_slide]
  simp only [assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,Iso.hom_inv_id,
    id_whiskerRight,id_comp,Iso.inv_hom_id,comp_id]

theorem spun_fourier (l : A ⟶ 𝟙_ C) (h : Invariant k C l) (D X : C) :
    spun k C r D ▷ X ≫ (α_ D A X).hom ≫ D ◁ (fourier k C l ▷ X ≫ a X) =
    (β_ D X).hom ≫ weight k C (t ≫ l) X ▷ D ≫ (β_ X D).hom := by
  rw [fourier_act]
  calc
    _ = spun k C r D ▷ X ≫ (D ⊗ A) ◁ p X ≫ (α_ _ _ _).inv ≫
        ((α_ D A A).hom ≫ D ◁ (m ≫ l) ≫ (ρ_ D).hom) ▷ X := by monoidal
    _ = D ◁ p X ≫ (α_ _ _ _).inv ≫ ((b D).inv ≫ (t ≫ l) ▷ D ≫ (λ_ D).hom) ▷ X := by
      rw [← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
        ← comp_whiskerRight,spun_form k C r h]
    _ = (D ◁ p X ≫ (α_ _ _ _).inv ≫ (b D).inv ▷ X ≫ (α_ _ _ _).hom) ≫
        (t ≫ l) ▷ (D ⊗ X) ≫ (λ_ _).hom := by monoidal
    _ = _ := by
      rw [inverse_slide]
      simp only [assoc]
      rw [whisker_exchange_assoc]
      unfold weight
      monoidal

variable {k C} {l : obj k C ⟶ 𝟙_ C} {c : k}

theorem spun_fourier_twist (h : Invariant k C l) (hc : u ≫ l = c • 𝟙 _) (D X : C) :
    spun k C r D ▷ X ≫ (α_ D A X).hom ≫ D ◁ ((fourier k C l ≫ t) ▷ X ≫ a X) =
    c • (doubleBraiding D X).hom := by
  rw [comp_whiskerRight,assoc,twist_act,← assoc (fourier k C l ▷ X),
    whiskerLeft_comp,← assoc _ _ (D ◁ θ X),← assoc,spun_fourier k C r l h,
    twisted_weight r h hc]
  simp only [Functor.id_obj,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,
    doubleBraiding,Iso.trans_hom,assoc]
  rw [braiding_naturality_left_assoc,← whiskerLeft_comp]
  simp

end CatLib.AdjointEnd
