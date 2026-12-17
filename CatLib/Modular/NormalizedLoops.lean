/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:10:11 +08:00
-/
module

public import CatLib.Modular.NormalizedTrace

/-! # The simple scalars of the two closed Hopf links -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory Limits MonoidalCategory CatLib.FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (ψ : 𝟭 C ≅ doubleDual C)

theorem partialTraceLeft_natural {C : Type*} [Category* C] [MonoidalCategory C] {X Y W D : C} (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C)
    (a : X ⊗ Y ⟶ X ⊗ Y) (b : X ⊗ W ⟶ X ⊗ W) (f : Y ⟶ W)
    (eq : X ◁ f ≫ b = a ≫ X ◁ f) :
    f ≫ partialTraceLeft u v b = partialTraceLeft u v a ≫ f := by
  calc
    _ = 𝟙 Y ⊗≫ ((𝟙_ C) ◁ f ≫ u ▷ W) ⊗≫ D ◁ b ⊗≫ v ▷ W ⊗≫ 𝟙 W := by
      dsimp only [partialTraceLeft]; monoidal
    _ = 𝟙 Y ⊗≫ u ▷ Y ⊗≫ D ◁ (X ◁ f ≫ b) ⊗≫ v ▷ W ⊗≫ 𝟙 W := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 Y ⊗≫ u ▷ Y ⊗≫ D ◁ a ⊗≫ ((D ⊗ X) ◁ f ≫ v ▷ W) ⊗≫ 𝟙 W := by
      rw [eq]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [partialTraceLeft]; monoidal

/-- Close the negative strand X to get a natural endomorphism of the moving
strand. There is no tensor condition on the closure. -/
def negativeLoop (X : C) : 𝟭 C ⟶ 𝟭 C where
  app Y := partialTraceLeft (bidualCup (ψ.app X)) (ε_ X (Xᘁ)) (doubleBraiding X Y).hom
  naturality {Y W} f := partialTraceLeft_natural _ _ _ _ f (by simp [doubleBraiding])

/-- EGNO (8.69) can close the negative strand first. -/
theorem normalizedS_eq_loop (X Y : C) : normalizedS k ψ X Y =
    positiveTrace k ψ ((negativeLoop k ψ X).app Y) / (leftDim k ψ X * rightDim k ψ Y) := by
  unfold normalizedS positiveTrace negativeTrace quantumDimension
  congr 2
  apply End.ext
  rw [comp_rightAdjointMate]
  exact (dualQuantumTrace_eq_closure (ψ.app X) _).trans
    ((partialTrace_interchange _ _ _ _ _).trans (leftQuantumTrace_eq_closure (ψ.app Y) _).symm)

omit [BraidedCategory C] in
theorem positiveTrace_smul {X : C} (s : k) (f : X ⟶ X) :
    positiveTrace k ψ (s • f) = s * positiveTrace k ψ f := by
  unfold positiveTrace
  rw [Linear.smul_comp, ← quantumDimensionLinear_apply, map_smul]
  rfl

omit [BraidedCategory C] in
theorem negativeTrace_smul {X : C} (s : k) (f : X ⟶ X) :
    negativeTrace k ψ (s • f) = s * negativeTrace k ψ f := by
  unfold negativeTrace
  rw [Linear.comp_smul, show rightAdjointMate (s • (ψ.inv.app X ≫ f)) =
      s • rightAdjointMate (ψ.inv.app X ≫ f) by simp [rightAdjointMate],
    ← quantumDimensionLinear_apply, map_smul]
  rfl

variable [IsAlgClosed k]

/-- On a simple open right strand the negative loop acts by the normalized
S-entry times the negative dimension of the closed strand. -/
theorem negativeLoop_simple (X Y : C) [Simple X] [Simple Y] :
    (negativeLoop k ψ X).app Y = (leftDim k ψ X * normalizedS k ψ X Y) • 𝟙 Y := by
  obtain ⟨c, eq⟩ := endomorphism_simple_eq_smul_id k (X := Y) ((negativeLoop k ψ X).app Y)
  rw [normalizedS_eq_loop, ← eq, positiveTrace_smul]
  erw [positiveTrace_id k ψ Y]
  congr 1
  field_simp [leftDim_ne_zero k ψ X, rightDim_ne_zero k ψ Y]

/-- The positive loop on a simple open left strand. -/
theorem positiveLoop_simple (X Y : C) [Simple X] [Simple Y] :
    partialTraceRight (η_ Y (Yᘁ)) (bidualCap (ψ.app Y)) (doubleBraiding X Y).hom =
      (rightDim k ψ Y * normalizedS k ψ X Y) • 𝟙 X := by
  obtain ⟨c, eq⟩ := endomorphism_simple_eq_smul_id k
    (partialTraceRight (η_ Y (Yᘁ)) (bidualCap (ψ.app Y)) (doubleBraiding X Y).hom)
  rw [normalizedS, ← eq, negativeTrace_smul, negativeTrace_id]
  congr 1
  field_simp [leftDim_ne_zero k ψ X, rightDim_ne_zero k ψ Y]

end CatLib.BraidedFusionTrace
