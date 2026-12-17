/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:27:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BalancedProjection
public import CatLib.FusionCategory.Frobenius.GeneratorTest
public import CatLib.FusionCategory.Frobenius.CentralPoint

/-! # A separability point tested on generators

The two outer scalar actions on the balanced product coincide. Hence
a point central on the degree-one generators extends after scaling
to a bimodule section up to a denominator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind bimodAbelian

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "T" => Bar.step (total X) (Bimod.regular (Mon.mk (total X)))
local notation "U" => balanced X
local notation "R" => InvariantAlgebra X

abbrev balancedπ : T ⟶ U := Bar.project B (unitPart B) (unitPart_idem B) (unitPart_mul B)

theorem balancedπ_mul : (balancedπ X).hom ≫ (balancedMul X).hom = μ[B] :=
  congrArg Bimod.Hom.hom (Bar.project_mul B (unitPart B) (unitPart_idem B) (unitPart_mul B))

theorem balanced_actions (a : 𝟙_ (Ind C) ⟶ B) :
    Invariant.left B U a = Invariant.right B U a :=
  Bar.project_balance B (unitPart B) (unitPart_idem B) (unitPart_mul B) a (unitPart_point a)

theorem splitAt_of_point (S : Submonoid R) (h : BaseColumns.GeneratedFreely X (Localization S))
    (t : S) (z : 𝟙_ (Ind C) ⟶ (U).X)
    (hc : generators X ≫ fromLeft B U z = generators X ≫ fromRight B U z)
    (hm : z ≫ (balancedMul X).hom = scalarPoint X t.val) :
    SplitAt X S := by
  have hr (a : 𝟙_ (Ind C) ⟶ B) :
      Invariant.left B P a ≫ fromRight B U z = fromRight B U z ≫ Invariant.left B U a := by
    rw [Invariant.regular, fromRight_scalar, balanced_actions]
  obtain ⟨s,hs⟩ := agree_after_scale X U _ _ (fromLeft_scalar B U z) hr hc S h
  let w := z ≫ Invariant.left B U (scalarPoint X s.val)
  have hw : fromLeft B U w = fromRight B U w := by
    unfold w
    rw [fromLeft_scale, fromRight_scale, hs]
  have ht : w ≫ (balancedMul X).hom = scalarPoint X (s*t).val := by
    unfold w
    rw [Category.assoc, Invariant.left_natural, ← Category.assoc, hm, Submonoid.coe_mul,
      scalarPoint_mul]
    erw [Invariant.comp_left B P (scalarPoint X s.val) (scalarPoint X t.val)]
    rw [invMul, Hochschild.pair, Category.assoc]
    rfl
  refine ⟨s*t, ofCentral B U w hw, Bimod.hom_ext _ _ ?_⟩
  exact (ofCentral_mul B U w hw (balancedMul X) _ ht).trans (Invariant.regular B _).symm

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
