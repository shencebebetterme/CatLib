/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:14:18 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.BalancedCoherence

/-! # The oplax structure on the underlying bimodule functor

The Frobenius functional is the counit. Its two dual-basis identities
are precisely the two unitality laws of the splitting.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k R : Type w} [Field k] [Ring R] [Algebra k R] {C : Type*} [Category* C]
    [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.LaxMonoidal]

namespace BimoduleTensor

variable (B : BimoduleTensor R F) (s : FrobeniusSystem k R)
    {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)

local notation "I" => 𝟙_ C

/-- The linear functional on the unit fiber. -/
def trace : F.obj I ⟶ 𝟙_ (ModuleCat k) :=
  ModuleCat.ofHom (s.φ.comp B.unit.symm.toLinearMap)

theorem trace_unit (a : R) : (B.trace s).hom (B.unit a) = s.φ a :=
  congrArg s.φ (B.unit.symm_apply_apply _)

theorem unit_left :
    (F.map (λ_ X).inv).hom x = fiberMul F (B.unit 1) x := by
  rw [B.one]
  exact congrArg (fun m => ModuleCat.Hom.hom m x) (left_unitality_inv F X).symm

theorem unit_right :
    (F.map (ρ_ X).inv).hom x = fiberMul F x (B.unit 1) := by
  rw [B.one]
  exact congrArg (fun m => ModuleCat.Hom.hom m x) (right_unitality_inv F X).symm

theorem split_left_unit (X : C) :
    (λ_ (F.obj X)).inv = F.map (λ_ X).inv ≫ B.split s I X ≫ B.trace s ▷ F.obj X := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (1 : k) ⊗ₜ[k] x = (B.trace s).hom.rTensor (F.obj X)
    ((B.split s I X).hom ((F.map (λ_ X).inv).hom x))
  rw [B.unit_left, split_mul, map_sum]
  let f := (endEvaluation F X x).comp B.left.toLinearMap
  trans (1 : k) ⊗ₜ[k] f (∑ i, s.φ (1 * s.p i) • s.q i)
  · rw [s.left]
    change _ = (1 : k) ⊗ₜ[k] endEvaluation F X x (B.left 1)
    rw [map_one]
    rfl
  · rw [map_sum, TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.rTensor_tmul, B.right_unit, B.trace_unit, map_smul,
      ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rfl

theorem split_right_unit (X : C) :
    (ρ_ (F.obj X)).inv = F.map (ρ_ X).inv ≫ B.split s X I ≫ F.obj X ◁ B.trace s := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change x ⊗ₜ[k] (1 : k) = (B.trace s).hom.lTensor (F.obj X)
    ((B.split s X I).hom ((F.map (ρ_ X).inv).hom x))
  rw [B.unit_right, split_mul, map_sum]
  let f := (endEvaluation F X x).comp (B.right.toLinearMap.comp
    (MulOpposite.opLinearEquiv k).toLinearMap)
  trans f (∑ i, s.φ (s.q i * 1) • s.p i) ⊗ₜ[k] (1 : k)
  · rw [s.right]
    change _ = endEvaluation F X x (B.right 1) ⊗ₜ[k] (1 : k)
    rw [map_one]
    rfl
  · rw [map_sum, TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.lTensor_tmul, B.left_unit, B.trace_unit, map_smul,
      TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rfl

/-- The forgetful functor out of bimodules is oplax monoidal by splitting
the balanced quotient with the chosen separable Frobenius system. -/
@[instance_reducible] def oplax : F.OplaxMonoidal where
  η := B.trace s
  δ := B.split s
  δ_natural_left := by
    intro X Y f Z
    simpa only [F.map_id, tensorHom_id] using B.split_natural s f (𝟙 Z)
  δ_natural_right := by
    intro X Y Z f
    simpa only [F.map_id, id_tensorHom] using B.split_natural s (𝟙 Z) f
  oplax_associativity := B.split_associativity s
  oplax_left_unitality := B.split_left_unit s
  oplax_right_unitality := B.split_right_unit s

end BimoduleTensor
end CatLib
