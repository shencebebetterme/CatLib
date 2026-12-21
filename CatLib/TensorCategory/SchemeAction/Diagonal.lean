/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:51:49 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Coinduction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The tensor product of the family is restriction along the diagonal -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  (T : Monad D) [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
namespace Functions
variable {T} (b : Functions k H T)
open Bimonad

def Diagonal : Prop := ∀ (X Y W : D) (f : W ⟶ T.obj X ⊗ T.obj Y),
  (∀ h, f ≫ b.op X h ▷ T.obj Y = f ≫ T.obj X ◁ b.op Y h) →
    ∃! g : W ⟶ T.obj (X ⊗ Y), g ≫ δ (F) X Y = f

open MonoidalPreadditive

theorem separate_middle {A V B W : D} (t : IsSumOfTensorUnits V)
    {f g : W ⟶ A ⊗ V ⊗ B}
    (h : ∀ p : V ⟶ 𝟙_ D, f ≫ A ◁ (p ▷ B ≫ (λ_ _).hom) = g ≫ A ◁ (p ▷ B ≫ (λ_ _).hom)) :
    f = g := by
  obtain ⟨n,v,p,d⟩ := resolve t
  have e : ∀ j, f ≫ A ◁ (p j ▷ B) = g ≫ A ◁ (p j ▷ B) :=
    fun j => (cancel_mono (A ◁ (λ_ B).hom)).mp (by rw [assoc,assoc,← whiskerLeft_comp, h,
      whiskerLeft_comp])
  have a := congrArg (fun z => f ≫ A ◁ (z ▷ B)) d
  have z := congrArg (fun z => g ≫ A ◁ (z ▷ B)) d
  simp only [sum_whiskerRight,comp_whiskerRight,whiskerLeft_sum,whiskerLeft_comp,
    Preadditive.comp_sum,← assoc,e,id_whiskerRight,whiskerLeft_id,comp_id] at a z
  exact a.symm.trans z

theorem diagonal (t : IsSumOfTensorUnits (T.obj (𝟙_ D))) (s : Function.Surjective (b.trace T))
    (m : MiddleLimit (F)) : b.Diagonal := by
  intro X Y W f h
  have z : f ≫ (r (F) X ▷ T.obj Y ≫ (α_ _ _ _).hom) = f ≫ T.obj X ◁ l (F) Y := by
    apply separate_middle t
    intro p
    obtain ⟨x,rfl⟩ := s p
    have a := h x
    rw [← b.eval_right x X,← b.eval_left x Y,right,left,comp_whiskerRight,comp_whiskerRight,
      whiskerLeft_comp] at a
    rw [assoc,assoc,assoc,← whiskerLeft_comp,whiskerLeft_comp _ (l _ _),← a]
    monoidal
  obtain ⟨g,d⟩ := Fork.IsLimit.lift' (m X Y).some f z
  exact ⟨g,d,fun v hv => Fork.IsLimit.hom_ext (m X Y).some (hv.trans d.symm)⟩

end Functions
end SchemeAction
end CatLib