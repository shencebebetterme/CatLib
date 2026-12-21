/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:48:46 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Functions

/-! # The regular family parametrized by the induced group scheme -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace TensorExactSequence
open MatrixCoefficient UnitHom.Small IsSumOfTensorUnits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L : D ⥤ C} (a : L ⊣ F)
local notation "W" => fiber k (i := i) (F := F)
local notation "J" => i ⋙ F
local notation "T" => a.toMonad
local notation "P" => L.obj (𝟙_ D)
local notation "K" => F.obj (P)
local notation "U" => 𝟙_ D

open SchemeAction
open scoped Bimonad

/-- The family parametrized by Spec of the actual induced Hopf algebra. -/
def regularFunctions :
    letI := a.leftAdjointOplaxMonoidal
    Bimonad.Cocommutative a.toMonad → Functions k (s.induced k).val a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  intro h
  let e := s.inducedHom k a
  have swap (f : (K) ⟶ 𝟙_ D) (X : D) :
      left (T).toFunctor f X = right (T).toFunctor f X := by
    simpa only [left,right,Bimonad.Induced.l,Bimonad.Induced.r,assoc] using h f X
  refine {
    op := evaluation (T) e
    natural := fun g _ _ f => natural (T).toFunctor (e g) f
    one := fun X => ?_
    mul := fun X g f => ?_
    tensor₁ := fun g X Y => left_tensor (T).toFunctor (e g) X Y
    tensor₂ := fun g X Y => (left_tensor (T).toFunctor (e g) X Y).trans ?_
    identity := fun g X => (identity_eval (k := k) (T) (e g) X).trans ?_
    product := fun g => ?_ }
  · change left (T).toFunctor (s.inducedHom k a 1) X = _
    rw [induced_one,counit_left]
  · change left (T).toFunctor (s.inducedHom k a (g * f)) X = _
    rw [induced_mul,← assoc ((T).map _)]
    exact convolution (T).toFunctor (e g) (e f) X
  · rw [swap]
    exact middle_eval (T).toFunctor (e g) X Y
  · rw [s.induced_counit k a]
    rfl
  · let := a.isLeftAdjoint
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
    let := L.additive_of_preservesBinaryBiproducts
    let : (T).toFunctor.Additive := inferInstanceAs (L ⋙ F).Additive
    obtain ⟨n,u,p,d,r⟩ := s.induced_comul k a
    refine ⟨n,fun j => e.symm ((T).map (u j) ≫ (T).μ.app _ ≫ e g),
      fun j => e.symm (p j),r g,fun X => ?_⟩
    simp only [SchemeAction.evaluation,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.apply_symm_apply]
    exact mul_resolution (T) u p d (e g) X

theorem regular_trace :
    letI := a.leftAdjointOplaxMonoidal
    ∀ (h : Bimonad.Cocommutative a.toMonad) (g : (s.induced k).val),
      (s.regularFunctions k a h).trace (T) g = s.inducedHom k a g := by
  let := a.leftAdjointOplaxMonoidal
  intro h g
  exact trace_eval (T) (s.inducedHom k a g)

end TensorExactSequence
end CatLib