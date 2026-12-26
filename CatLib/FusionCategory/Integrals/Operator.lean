/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:12:52 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.ToUnit

/-! # Natural operators of integrals at the unit -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

def operate (t : 𝟙_ C ⟶ A) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ t ▷ X ≫ adjointAction k a X

theorem operate_natural (t : 𝟙_ C ⟶ A) {X Y : C} (f : X ⟶ Y) :
    f ≫ operate k a t Y = operate k a t X ≫ f := by
  have h : A ◁ f ≫ adjointAction k a Y = adjointAction k a X ≫ f :=
    (transferFamily (I.obj (𝟙_ C)) ε₀).naturality f
  unfold operate
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, h, assoc, assoc]

theorem adjointAction_one : adjointAction k a (𝟙_ C) = (ρ_ A).hom ≫ ε₀ := by
  unfold adjointAction
  rw [HalfBraiding.β_unit_hom]
  monoidal

theorem operate_one (t : 𝟙_ C ⟶ A) : operate k a t (𝟙_ C) = t ≫ ε₀ := by
  rw [operate, adjointAction_one]
  monoidal

variable {t : 𝟙_ C ⟶ (I.obj (𝟙_ C)).1}

theorem left_operate (h : LeftInvariant m ε₀ t) (X : C) :
    A ◁ operate k a t X ≫ adjointAction k a X =
      ε₀ ▷ X ≫ (λ_ X).hom ≫ operate k a t X := by
  have he : A ◁ t ≫ m = ε₀ ▷ (𝟙_ C) ≫ (λ_ _).hom ≫ t := h
  calc
    _ = (ρ_ A).inv ▷ X ≫ (A ◁ t ≫ m) ▷ X ≫ adjointAction k a X := by
      erw [comp_whiskerRight, assoc, adjointAction_mul]
      unfold operate
      monoidal
    _ = _ := by rw [he]; unfold operate; monoidal

theorem right_operate (h : RightInvariant m ε₀ t) (X : C) :
    adjointAction k a X ≫ operate k a t X =
      ε₀ ▷ X ≫ (λ_ X).hom ≫ operate k a t X := by
  have he : t ▷ A ≫ m = (𝟙_ C) ◁ ε₀ ≫ (ρ_ _).hom ≫ t := h
  calc
    _ = (λ_ A).inv ▷ X ≫ (t ▷ A ≫ m) ▷ X ≫ adjointAction k a X := by
      erw [comp_whiskerRight, assoc ((t ▷ _) ▷ X), adjointAction_mul, associator_naturality_left_assoc,
        ← whisker_exchange_assoc]
      unfold operate
      monoidal
    _ = _ := by rw [he]; unfold operate; monoidal

theorem operate_square (h : UnitIntegral a t) (X : C) :
    operate k a t X ≫ operate k a t X =
      (λ_ X).inv ≫ (t ≫ ε₀) ▷ X ≫ (λ_ X).hom ≫ operate k a t X := by
  rw [comp_whiskerRight, assoc]
  rcases h with h|h
  · rw [← left_operate k a h, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    rfl
  · rw [← right_operate k a h, ← assoc (t ▷ X), ← assoc]
    rfl

theorem trivial_of_iso (h : UnitIntegral a t) (X : C) [IsIso (operate k a t X)] :
    adjointAction k a X = ε₀ ▷ X ≫ (λ_ X).hom := by
  rcases h with h|h
  · apply (cancel_epi (A ◁ operate k a t X)).mp
    erw [left_operate k a h, whisker_exchange_assoc, leftUnitor_naturality]
  · apply (cancel_mono (operate k a t X)).mp
    rw [right_operate k a h, assoc]

end CatLib.FusionCenter.Integrals
