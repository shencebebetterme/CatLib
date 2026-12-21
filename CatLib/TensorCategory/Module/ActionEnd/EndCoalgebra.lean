/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:25:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.TwoSidedIntegral
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-! # The coalgebra and normalized two-sided integrals of the adjoint end -/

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

local notation "Δ" => coproduct k C
local notation "i" => unit k C
local notation "j" => augment k C


omit [BraidedCategory C] in
theorem slide_aug (X : C) : (b X).hom ≫ X ◁ j = a X ≫ (ρ_ X).inv := by
  apply (cancel_mono (ρ_ X).hom).mp
  rw [assoc,assoc,Iso.inv_hom_id,comp_id]
  calc
    _ = A ◁ (ρ_ X).inv ≫ (α_ _ _ _).inv ≫ (b X).hom ▷ (𝟙_ C) ≫
      (α_ _ _ _).hom ≫ X ◁ a (𝟙_ C) ≫ (ρ_ X).hom := by
      unfold augment
      monoidal
    _ = A ◁ (ρ_ X).inv ≫ a (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom := by simp only [act_tensor,assoc]
    _ = _ := by rw [act_nat_assoc,Iso.inv_hom_id,comp_id]

theorem coproduct_aug : Δ ≫ A ◁ j = (ρ_ A).inv := by
  apply test_ext k C
  intro X
  rw [test_map,coproduct_test,slide_aug]
  unfold test
  rw [braiding_tensorUnit_left]
  monoidal

variable {k C}

theorem coproduct_assoc (nd : Nondegenerate k C) :
    Δ ≫ A ◁ Δ = Δ ≫ Δ ▷ A ≫ (α_ _ _ _).hom := by
  apply insert_ext nd
  intro X
  calc
    _ = (p X ≫ Δ ▷ X ≫ (α_ _ _ _).hom) ≫ A ◁ (Δ ▷ X ≫ (α_ _ _ _).hom) ≫
        A ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by monoidal
    _ = (p X ≫ Δ ▷ X ≫ (α_ _ _ _).hom) ≫ A ◁ (A ◁ p X) ≫
        A ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by
      rw [insert_coproduct,assoc,← whiskerLeft_comp_assoc,insert_coproduct,
        whiskerLeft_comp,assoc,assoc]
    _ = (p X ≫ A ◁ p X) ≫ Δ ▷ (A ⊗ X) ≫ (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).inv ≫
        (α_ _ _ _).inv := by
      simp only [assoc]
      rw [whisker_exchange_assoc]
      monoidal
    _ = _ := by rw [← insert_coproduct]; monoidal

@[instance_reducible] def coalgebra (nd : Nondegenerate k C) : ComonObj A where
  counit := j
  comul := Δ
  comul_counit := coproduct_aug k C
  counit_comul := by
    apply (cancel_mono (λ_ A).hom).mp
    rw [assoc,contractions nd,← assoc,coproduct_aug,Iso.inv_hom_id,Iso.inv_hom_id]
  comul_assoc := coproduct_assoc nd

/-- Both equations (7.5), with the unitors displayed. -/
structure NormalizedIntegral (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C]
    [FiniteTensorCategory k C] [BraidedCategory C] (l : obj k C ⟶ 𝟙_ C) : Prop where
  left : coproduct k C ≫ l ▷ obj k C ≫ (λ_ _).hom = l ≫ unit k C
  right : coproduct k C ≫ obj k C ◁ l ≫ (ρ_ _).hom = l ≫ unit k C
  norm : normalized k C l

theorem integral_iff (nd : Nondegenerate k C) (l : A ⟶ 𝟙_ C) :
    NormalizedIntegral k C l ↔ Invariant k C l ∧ normalized k C l := by
  refine ⟨fun h => ⟨fun X => ?_,h.norm⟩,
    fun ⟨h,n⟩ => ⟨left_integral nd h,right_integral k C h,n⟩⟩
  change (b X).hom ≫ X ◁ l = _
  have e : Δ ≫ A ◁ l = l ≫ p (𝟙_ C) := by
    rw [insert_unit,← assoc,← h.right]
    simp
  rw [← coproduct_test,← test_map,e]
  have u := test_insert k C X (𝟙_ C)
  rw [braiding_inv_tensorUnit_right] at u
  rw [← u]
  simp only [test,comp_whiskerRight,assoc]

end CatLib.AdjointEnd
