/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:20:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MiddleCycles
public import CatLib.FusionCategory.Frobenius.ScaledPoints
public import CatLib.FusionCategory.Frobenius.MiddleComparison

/-! # A scalar-linear section suffices for local exactness

Right linearity need only be tested on separate invariant points.
This reduces the construction of the contraction to ordinary linear
algebra on columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

namespace Hochschild.Bar
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (B : Ind C) [MonObj B]
local notation "P" => Bimod.regular (Mon.mk B)
local notation "T" => step B (Bimod.regular (Mon.mk B))

theorem right_of_points (v : B ⟶ B ⊗ B)
    (h : ∀ b : 𝟙_ (Ind C) ⟶ B,
      Invariant.right B P b ≫ v = v ≫ Invariant.right B T b) :
    B ◁ unitPart B ≫ μ[B] ≫ v = B ◁ unitPart B ≫ v ▷ B ≫ right B B := by
  apply IndTensor.hom_ext
  intro A z
  rw [← Category.assoc, ← Category.assoc z]
  refine selected_induction (X := B) (Y := B) z
    (fun w => w ≫ μ[B] ≫ v = w ≫ v ▷ B ≫ right B B) (by simp)
    (fun _ _ hx hy => by rw [Preadditive.add_comp, Preadditive.add_comp, hx, hy]) ?_
  intro x b
  have eq := h b
  change ((ρ_ B).inv ≫ B ◁ b ≫ μ[B]) ≫ v =
    v ≫ (ρ_ (B ⊗ B)).inv ≫ (B ⊗ B) ◁ b ≫ right B B at eq
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc] at eq
  simpa only [Category.assoc] using congrArg (fun f => x ≫ f) eq

theorem insert_right_scalar (b : 𝟙_ (Ind C) ⟶ B) :
    insert B B ≫ Invariant.right B T b = (ρ_ B).inv ≫ B ◁ b := by
  erw [Invariant.comp_right B T b (insert B B), MonoidalCategory.tensorHom_def', Category.assoc]
  change _ ≫ _ ≫ insert B B ▷ B ≫ right B B = _
  rw [insert_right, Category.comp_id]

end Hochschild.Bar

namespace BraidCoinvariants.IndAlgebra
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X : C)
local notation "B" => total X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "T" => Bar.step (total X) (Bimod.regular (Mon.mk (total X)))
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    bimodAbelian

theorem middleExact_of_section (S : Submonoid (InvariantAlgebra X)) (s : S) (v : B ⟶ B ⊗ B)
    (hv : v ≫ B ◁ unitPart B = v) (hm : v ≫ μ[B] = Invariant.left B P (scalarPoint X s.val))
    (hr : ∀ b : 𝟙_ (Ind C) ⟶ B,
      Invariant.right B P b ≫ v = v ≫ Invariant.right B T b) :
    MiddleExactAt X S := by
  intro n
  apply exactAtPoints_of_scaled X S _ _ ((Bar.ordinaryMiddle B).d_comp_d _ _ _)
  intro U x hx
  exact ⟨s, Bar.lift_middle_cycle B (unitPart B) (unitPart_idem B) (unitPart_mul B)
    _ v hv hm (Bar.right_of_points B v hr) n x hx⟩

end BraidCoinvariants.IndAlgebra
end CatLib.Frobenius
