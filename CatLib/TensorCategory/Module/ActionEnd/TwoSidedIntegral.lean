/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:24:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Coproduct
public import CatLib.TensorCategory.Module.ActionEnd.ModularAction

/-! # Both integral equations for the adjoint end -/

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


theorem insert_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ p Y = p X ≫ A ◁ f := by
  rw [insert,insert,leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,
    associator_naturality_right_assoc,← whiskerLeft_comp,act_nat,
    whiskerLeft_comp,assoc,assoc,assoc]

theorem weight_nat {X Y : C} (l : A ⟶ 𝟙_ C) (f : X ⟶ Y) :
    f ≫ weight k C l Y = weight k C l X ≫ f := by
  unfold weight
  rw [← assoc,insert_nat,assoc,whisker_exchange_assoc,leftUnitor_naturality,assoc,assoc]

theorem right_integral {l : A ⟶ 𝟙_ C} (h : Invariant k C l) :
    Δ ≫ A ◁ l ≫ (ρ_ A).hom = l ≫ i := by
  apply (cancel_mono (ρ_ A).inv).mp
  rw [assoc,assoc,Iso.hom_inv_id,comp_id,assoc,← insert_unit]
  apply test_ext k C
  intro X
  rw [test_map,coproduct_test,show (b X).hom ≫ X ◁ l = _ from h X]
  have u := test_insert k C X (𝟙_ C)
  rw [braiding_inv_tensorUnit_right] at u
  rw [← u]
  simp only [test,comp_whiskerRight,assoc]

variable {k C}

theorem insert_ext (nd : Nondegenerate k C) {V : C} {f w : A ⟶ V}
    (h : ∀ X, p X ≫ f ▷ X = p X ≫ w ▷ X) : f = w := by
  have e : Q k C ≫ f ▷ A = Q k C ≫ w ▷ A := by
    apply read_ext k C
    intro X
    rw [read_left,read_left]
    exact h X
  obtain ⟨q,hq⟩ := nd
  let := q
  change η_ A A = Q k C at hq
  rw [← hq] at e
  have y := congrArg (tensorRightHomEquiv (𝟙_ C) A A V).symm e
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,cancel_epi] at y
  exact y

theorem contractions (nd : Nondegenerate k C) (l : A ⟶ 𝟙_ C) :
    Δ ≫ l ▷ A ≫ (λ_ A).hom = Δ ≫ A ◁ l ≫ (ρ_ A).hom := by
  apply insert_ext nd
  intro X
  calc
    _ = (p X ≫ Δ ▷ X ≫ (α_ _ _ _).hom) ≫ l ▷ (A ⊗ X) ≫ (λ_ _).hom := by monoidal
    _ = weight k C l X ≫ p X := by
      rw [insert_coproduct,assoc,whisker_exchange_assoc,leftUnitor_naturality]
      simp only [weight,assoc]
    _ = _ := by
      rw [insert_nat,weight,whiskerLeft_comp,whiskerLeft_comp,← assoc,← insert_coproduct]
      monoidal

theorem left_integral (nd : Nondegenerate k C) {l : A ⟶ 𝟙_ C} (h : Invariant k C l) :
    Δ ≫ l ▷ A ≫ (λ_ A).hom = l ≫ i := by
  rw [contractions nd,right_integral k C h]

end CatLib.AdjointEnd
