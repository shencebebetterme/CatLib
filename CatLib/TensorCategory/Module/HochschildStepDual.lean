/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:42:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildComponents
public import CatLib.TensorCategory.Module.HochschildDinaturality
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor

/-! # Moving a morphism through dual factors of a tensor word -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.Words.Step

open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
local notation "Word" => DavydovYetter.Multilinear.Word
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Covariant map on the negative tensor word. -/
def negative {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Step Cᴹᵒᵖ x y) : (wordPair n x).2 ⟶ (wordPair n y).2 := by
  induction q with
  | head g s => exact g ▷ (wordPair _ s).2
  | tail Y q ih => exact Y ◁ ih

/-- The same arrow acts contravariantly on the tensor product of dual factors. -/
def positive {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Step Cᴹᵒᵖ x y) : (wordPair n y).1 ⟶ (wordPair n x).1 := by
  induction q with
  | head g s => exact (g.unmopᘁ) ▷ (wordPair _ s).1
  | tail Y q ih => exact ((unmop Y)ᘁ : C) ◁ ih

/-- The tensor word specifies a choice of right dual for its negative factors. -/
@[instance_reducible] def wordDual {n : ℕ} (x : Word Cᴹᵒᵖ n) : HasRightDual (unmop (wordPair n x).2) :=
  { rightDual := (wordPair n x).1, exact := wordPairing n x }

/-- These two arrows are mates for the exact pairing of the two tensor words. -/
theorem mate {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Step Cᴹᵒᵖ x y) :
    @rightAdjointMate C _ _ _ _ (wordDual x) (wordDual y) q.negative.unmop = q.positive := by
  induction q with
  | head g s =>
    let := wordDual s
    change @rightAdjointMate C _ _ _ _ hasRightDualTensor hasRightDualTensor
      (unmop (wordPair _ s).2 ◁ g.unmop) = _
    rw [← id_tensorHom,FusionCenter.tensorPairing_rightMate,rightAdjointMate_id,MonoidalCategory.tensorHom_id]
    rfl
  | tail Y q ih =>
    rename_i n x y
    let := wordDual x
    let := wordDual y
    change @rightAdjointMate C _ _ _ _ hasRightDualTensor hasRightDualTensor
      (q.negative.unmop ▷ unmop Y) = _
    rw [← MonoidalCategory.tensorHom_id,FusionCenter.tensorPairing_rightMate,rightAdjointMate_id,id_tensorHom,ih]
    rfl

end CatLib.InternalHochschild.Words.Step
