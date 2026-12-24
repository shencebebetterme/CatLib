/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:39:17 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.Ocneanu
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Relative injectivity for a multifusion source

The central coaugmentation splits in characteristic zero. Its tensor
product with a coefficient expresses that coefficient as a retract
of a relatively injective object.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [MultifusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [F.Additive] [F.Linear k] [∀ X Y : D, Module.Finite k (X ⟶ Y)]

local notation "a" => FusionCategory.centralInductionAdjunction k C

variable (B : RelativeCenter F) [HasRightDual B]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem injective_of_split [IsSplitMono ((a).unit.app (𝟙_ (Center C)))] :
    IsInjectiveRelativeTo (RelativeCenter.forget F) B := by
  let := coaugmentation_split k F
  let i : B ⟶ B ⊗ coinducedUnit k F := (ρ_ B).inv ≫ B ◁ coaugmentation k F
  let hi : IsSplitMono i := by
    change IsSplitMono ((ρ_ B).inv ≫ (tensorLeft B).map (coaugmentation k F))
    infer_instance
  intro X Y j hj f
  obtain ⟨t, ht⟩ := injective_term k F B 0 j (f ≫ i)
  exact ⟨t ≫ retraction i, by rw [← assoc, ht, assoc, IsSplitMono.id, comp_id]⟩

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The unit of the source can have any number of simple summands. -/
theorem injective_multifusion [CharZero k] :
    IsInjectiveRelativeTo (RelativeCenter.forget F) B := by
  let := FusionCategory.centralInductionUnit_split k (𝟙_ (Center C))
  exact injective_of_split k F B

end CatLib.DavydovYetter.Bar
