/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:23:10 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Interchange

/-! # Sliding a map across the contracted block in a Sweedler power -/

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
variable [IsAlgClosed k] {D : C} (d : IsTensorInvertible D)
  {t : 𝟙_ C ⟶ (I.obj D).1} (h : LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) t)

def insertBlock (W X : C) : X ⟶ (ᘁW : C) ⊗ W ⊗ X :=
  (λ_ X).inv ≫ η_ (ᘁW) W ▷ X ≫ (α_ _ _ _).hom

def removeBlock (W Y : C) : (Y ⊗ W) ⊗ (ᘁW : C) ⟶ Y :=
  (α_ _ _ _).hom ≫ Y ◁ ε_ (ᘁW) W ≫ (ρ_ Y).hom

variable {W V X Y : C}

/-- Contraction along W with arbitrary reassociation or cut map g. -/
def contract (g : W ⊗ X ⟶ Y ⊗ W) : X ⟶ Y ⊗ D :=
  insertBlock k W X ≫ interchange k a d h (W ⊗ X) (ᘁW) ≫
    (g ▷ (ᘁW : C)) ▷ D ≫ removeBlock k W Y ▷ D

omit [IsAlgClosed k] in
private theorem insert_input (W : C) (f : X ⟶ Y) :
    f ≫ insertBlock k W Y = insertBlock k W X ≫ (ᘁW : C) ◁ (W ◁ f) := by
  unfold insertBlock
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

omit [IsAlgClosed k] in
private theorem insert_move (X : C) (w : V ⟶ W) :
    insertBlock k V X ≫ (ᘁV : C) ◁ (w ▷ X) =
      insertBlock k W X ≫ (ᘁw) ▷ (W ⊗ X) := by
  unfold insertBlock
  calc
    _ = (λ_ X).inv ≫ (η_ (ᘁV) V ≫ (ᘁV : C) ◁ w) ▷ X ≫ (α_ _ _ _).hom := by monoidal
    _ = _ := by rw [← coevaluation_comp_leftAdjointMate]; monoidal

omit [IsAlgClosed k] in
private theorem remove_output (W : C) (f : X ⟶ Y) :
    (f ▷ W) ▷ (ᘁW : C) ≫ removeBlock k W Y = removeBlock k W X ≫ f := by
  unfold removeBlock
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  monoidal

omit [IsAlgClosed k] in
private theorem remove_move (Y : C) (w : V ⟶ W) :
    (Y ◁ w) ▷ (ᘁW : C) ≫ removeBlock k W Y =
      (Y ⊗ V) ◁ (ᘁw) ≫ removeBlock k V Y := by
  unfold removeBlock
  rw [associator_naturality_middle_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation]

theorem contract_input {X' : C} (f : X' ⟶ X) (g : W ⊗ X ⟶ Y ⊗ W) :
    f ≫ contract k a d h g = contract k a d h (W ◁ f ≫ g) := by
  unfold contract
  rw [← assoc,insert_input,assoc,interchange_first_assoc,comp_whiskerRight,
    comp_whiskerRight,assoc]

theorem contract_output {Y' : C} (f : Y ⟶ Y') (g : W ⊗ X ⟶ Y ⊗ W) :
    contract k a d h g ≫ f ▷ D = contract k a d h (g ≫ f ▷ W) := by
  unfold contract
  simp only [assoc,comp_whiskerRight]
  rw [← comp_whiskerRight ((f ▷ W) ▷ (ᘁW : C)), remove_output, comp_whiskerRight]

/-- Cyclicity in the contracted block allows different objects on either
side of a cut. No invertibility of the sliding map is required. -/
theorem contract_move (w : V ⟶ W) (g : W ⊗ X ⟶ Y ⊗ V) :
    contract k a d h (w ▷ X ≫ g) = contract k a d h (g ≫ Y ◁ w) := by
  unfold contract
  rw [comp_whiskerRight, comp_whiskerRight, assoc, ← interchange_first_assoc,
    ← assoc, insert_move, assoc, interchange_second_assoc,
    ← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight, assoc,
    ← comp_whiskerRight ((Y ⊗ V) ◁ (ᘁw)), ← remove_move]
  simp only [comp_whiskerRight,assoc]

end CatLib.FusionCenter.Integrals
