/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:53:07 +08:00
-/
module

import CatLib.FusionCategory.Unitarity.TensorReduction
import CatLib.FusionCategory.Morita.RestrictLeft
import CatLib.FusionCategory.Unitarity.ReverseTensor
import CatLib.TensorCategory.Unitary.RegularAction

/-! # Tensor functors, unitary replacements and the regular bimodule -/

open CatLib CatLib.Unitary CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

section

variable {C D : Type*} [Category* C] [Category* D] [UFC C] [UFC D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]

-- The small-universe hypothesis gives a monoidal, additive and linear
-- replacement, with no relation between either pair of universes.
example (h : ∀ {A B : Type 1} [Category.{0} A] [Category.{0} B] [UFC A] [UFC B]
    (H : A ⥤ B) [H.Monoidal] [H.Additive] [H.Linear ℂ], IsUnitarizable H) :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (i : F ≅ G),
      i.hom.IsMonoidal ∧ IsUnitary G ∧ G.Additive ∧ G.Linear ℂ := by
  obtain ⟨G,m,i,p,u⟩ := isUnitarizable_iff.mp (tensor_reduction h F)
  exact ⟨G,m,i,p,u,Functor.additive_of_iso i,Functor.linear_of_iso ℂ i⟩

variable {E : Type*} [Category* E] [UFC E] (G : D ⥤ E) [G.Monoidal]

example [G.IsEquivalence] (u : IsUnitary G) (e : IsUnitarizable (F ⋙ G)) :
    IsUnitarizable F :=
  (u.postcomp_iff F).mp e

end

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [UFC C] [UFC D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]

local notation "M" => FiniteSemisimpleBimoduleCategory.ofFunctor ℂ F

noncomputable example : FiniteSemisimpleBimoduleCategory.{1,0} ℂ C D := M
example : (M).carrier = D := rfl
example : (M).leftAction = RestrictAction.action F D := rfl
example : (M).rightAction = (inferInstance : MonoidalRightAction D D) := rfl
example : (M).bimodule = RestrictAction.bimodule F D D := rfl

attribute [local instance] monoidalOppositeLeftAction UnitaryFusionCategory.reverseTensor
  regularRightLinearModuleCategory DaggerAction.regularRight DaggerAction.regularLeft

example : LinearModuleCategory Dᴹᵒᵖ D ℂ := inferInstance
example : DaggerAction Dᴹᵒᵖ D := inferInstance
example : DaggerAction D D := inferInstance

end
