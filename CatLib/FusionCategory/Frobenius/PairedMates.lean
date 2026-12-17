/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:57:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.FusionCategory.Frobenius.SumTensor

/-! # Mates with specified pairings on each summand -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory MonoidalPreadditive FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {X Y Z A B G : C}

namespace Paired
variable (a : ExactPairing X A) (b : ExactPairing Y B) (c : ExactPairing Z G)

def mate (f : X ⟶ Y) : B ⟶ A :=
  @rightAdjointMate C _ _ X Y (@HasRightDual.mk C _ _ X A a) (@HasRightDual.mk C _ _ Y B b) f

theorem id : mate a a (𝟙 X) = 𝟙 A :=
  @rightAdjointMate_id C _ _ X (@HasRightDual.mk C _ _ X A a)

theorem comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mate b c g ≫ mate a b f = mate a c (f ≫ g) :=
  (@comp_rightAdjointMate C _ _ X Y Z (@HasRightDual.mk C _ _ X A a) (@HasRightDual.mk C _ _ Y B b)
    (@HasRightDual.mk C _ _ Z G c) f g).symm

theorem eval (f : X ⟶ Y) :
    mate a b f ▷ X ≫ a.evaluation' = B ◁ f ≫ b.evaluation' :=
  @rightAdjointMate_comp_evaluation C _ _ X Y (@HasRightDual.mk C _ _ X A a) (@HasRightDual.mk C _ _ Y B b) f

theorem ext {f g : B ⟶ A} (e : f ▷ X ≫ a.evaluation' = g ▷ X ≫ a.evaluation') : f = g := by
  let : HasRightDual X := @HasRightDual.mk C _ _ X A a
  apply (cancel_mono (λ_ A).inv).mp
  exact ((tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) (Y := B) f).symm.trans
    (congrArg (tensorRightHomEquiv B X A (𝟙_ C)) e)).trans
      (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) (Y := B) g)

open Functor.LaxMonoidal Functor.OplaxMonoidal

@[instance_reducible] def push (F : C ⥤ D) [F.Monoidal] : ExactPairing (F.obj X) (F.obj A) :=
  let := a
  mapExactPairing F X A

theorem map (F : C ⥤ D) [F.Monoidal] (f : X ⟶ Y) :
    F.map (mate a b f) = mate (push a F) (push b F) (F.map f) := by
  apply ext (push a F)
  rw [eval]
  change _ ≫ μ F A X ≫ F.map a.evaluation' ≫ η F =
    _ ≫ μ F B Y ≫ F.map b.evaluation' ≫ η F
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc, eval]

variable [Preadditive C] [MonoidalPreadditive C]

theorem zero : mate a b 0 = 0 := by
  simp [mate,rightAdjointMate]

theorem sum {ι : Type} [Fintype ι] (f : ι → (X ⟶ Y)) :
    ∑ i, mate a b (f i) = mate a b (∑ i, f i) := by
  simp [mate, rightAdjointMate, sum_whiskerRight, whiskerLeft_sum,
    Preadditive.comp_sum, Preadditive.sum_comp]

end Paired
end CatLib.Frobenius.FusionTree
