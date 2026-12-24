/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:05:57 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Prepend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Vanishing on words containing the tensor unit

This is the normalization condition in the original multilinear
variables. A universal coend expansion in another variable
preserves and reflects it.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable [MonoidalCategory C] [Preadditive D] [MonoidalPreadditive D]

/-- A cochain vanishes as soon as any of its inputs is the unit. -/
def UnitInputs : {n : ℕ} → {P R Q : D} → Family F n P R Q → Prop
  | 0, _, _, _, _ => True
  | _+1, _, _, _, t => atHead t (𝟙_ C) = 0 ∧ ∀ X, UnitInputs (atHead t X)

variable {I : Type*} [Category* I] {L B H : I ⥤ D} {R Q : D} {n : ℕ}
variable (p : HopfDouble.Universal L B) (b : B ⋙ tensorRight R ≅ H)

omit [MonoidalCategory C] in
theorem spread_zero (i : I) :
    spread p b (0 : Family F n p.obj R Q) i = 0 := by
  have h := prepend_sub (W := B.obj i) (p.part.app i) (b.hom.app i)
    (0 : Family F n p.obj R Q) 0
  simpa only [sub_self, spread] using h

variable [RightRigidCategory D]

omit [MonoidalCategory C] in
theorem spread_zero_iff (t : Family F n p.obj R Q) :
    (∀ i, spread p b t i = 0) ↔ t = 0 :=
  ⟨fun h => spread_injective p b (funext fun i => (h i).trans (spread_zero p b i).symm),
    by rintro rfl; exact fun i => spread_zero p b i⟩

theorem unitInputs_spread_iff (t : Family F n p.obj R Q) :
    (∀ i, UnitInputs (spread p b t i)) ↔ UnitInputs t := by
  induction n generalizing L H R with
  | zero => exact ⟨fun _ => True.intro, fun _ _ => True.intro⟩
  | succ n ih =>
    constructor
    · intro h
      constructor
      · apply (spread_zero_iff (p.tensor (F.obj (𝟙_ C))) (shiftIso b _) _).mp
        exact fun i => (h i).1
      · intro X
        apply (ih (p.tensor (F.obj X)) (shiftIso b _) _).mp
        exact fun i => (h i).2 X
    · intro h i
      constructor
      · exact (spread_zero_iff (p.tensor (F.obj (𝟙_ C))) (shiftIso b _)
          (atHead t (𝟙_ C))).mpr h.1 i
      · intro X
        exact (ih (p.tensor (F.obj X)) (shiftIso b _) (atHead t X)).mpr (h.2 X) i

end CatLib.DavydovYetter.Bar
