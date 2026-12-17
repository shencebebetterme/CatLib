/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:13:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SelectedChains
public import CatLib.FusionCategory.Frobenius.MiddleBar
public import CatLib.FusionCategory.Frobenius.IndTrace

/-! # Insertion from the bar with trivial middle slots

For arbitrary algebra objects in the braided fusion ind-completion,
the selected complex contributes only ordinary cycles in degree three.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (B : Ind C) [MonObj B]
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    bimodAbelian Rotation.trace_additive
local notation "P" => Bimod.regular (Mon.mk B)
local notation "q" => unitPart B

abbrev ordinaryMiddle := middleBar B q (unitPart_idem B) (unitPart_mul B)
abbrev ordinaryInclusion := middleInclusion B q (unitPart_idem B) (unitPart_mul B)

theorem selected_three (z : ChainsThree B) :
    z ≫ selectSlots B P q 3 ∈ LinearMap.range (compareThree B ℂ) := by
  apply selected_extend (X := (B ⊗ B) ⊗ B) (B := B) (selectSlots B P q 2) (compareTwo B ℂ)
  intro y
  apply selected_extend (X := B ⊗ B) (B := B) (selectSlots B P q 1) (pairLinear ℂ B B)
  intro w
  change w ≫ (𝟙 B ⊗ₘ q) ∈ LinearMap.range (pairLinear ℂ B B)
  rw [id_tensorHom]
  exact selected_pair B B w

theorem inserts_ordinary (p : Rotation ℂ (Ind C)) :
    Inserts B p (ordinaryMiddle B) (ordinaryInclusion B) := by
  apply inserts_middle B q (unitPart_idem B) (unitPart_mul B) p _ (compareTwo_injective B)
  intro z hz
  have h := selected_three B z
  rw [hz] at h
  exact h

end CatLib.Frobenius.Hochschild.Bar
