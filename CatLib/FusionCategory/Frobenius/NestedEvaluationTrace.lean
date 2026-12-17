/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:53:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NestedEvaluation
public import CatLib.FusionCategory.Dimension.NormalizedTrace
public import CatLib.TensorCategory.Pivotal.SphericalTrace
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The two test columns of the diagonal action

For `U = Vᘁ ⊗ V` the two columns in §8.2 of Hexagon 2612.01644v2 close to
the pivotal trace of a composite. The first column is the actual mate of
the test row, including the duality comparison of the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {V U : C}
attribute [local instance 2000] RightRigidCategory.rightDual

/-- Convert a row into a column of the right dual. -/
def dualTestColumn (x : U ⟶ 𝟙_ C) : 𝟙_ C ⟶ (Uᘁ : C) :=
  (unitRightDual (C := C)).inv ≫ xᘁ

/-- The test row `ξ_f` of §8.2. -/
def diagonalRow (f : V ⟶ V) : (Vᘁ : C) ⊗ V ⟶ 𝟙_ C :=
  (Vᘁ : C) ◁ f ≫ ε_ V (Vᘁ)

/-- The pivotal test column `u_g` of §8.2. -/
def diagonalColumn (p : PivotalStructure C) (g : V ⟶ V) :
    𝟙_ C ⟶ (Vᘁ : C) ⊗ V := rotationCup p V ≫ (Vᘁ : C) ◁ g

theorem dualTestColumn_evaluation (x : U ⟶ 𝟙_ C) :
    dualTestColumn x ▷ U ≫ ε_ U (Uᘁ) = (λ_ U).hom ≫ x := by
  have h : (unitRightDual (C := C)).inv ▷ (𝟙_ C) ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ) = (ρ_ (𝟙_ C)).hom :=
    rightDualIso_evaluation exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact
  rw [dualTestColumn, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, h]
  monoidal

/-- Pairing a dual test column with a column is the original contraction. -/
theorem dualTestColumn_pair (x : U ⟶ 𝟙_ C) (y : 𝟙_ C ⟶ U) :
    (λ_ (𝟙_ C)).inv ≫ (dualTestColumn x ⊗ₘ y) ≫ ε_ U (Uᘁ) = y ≫ x := by
  rw [tensorHom_def', Category.assoc, dualTestColumn_evaluation, leftUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

theorem diagonalColumn_row (p : PivotalStructure C) (f g : V ⟶ V) :
    diagonalColumn p g ≫ diagonalRow f = p.rightTrace (g ≫ f) := by
  simp only [diagonalColumn, diagonalRow, PivotalStructure.rightTrace, whiskerLeft_comp,
    Category.assoc]

end Rigid

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) {V A A' : C}

/-- The trace-pairing scalar associated with the two columns. -/
theorem diagonalColumn_row_trace (hp : p.IsSpherical) (f g : V ⟶ V) :
    diagonalColumn p g ≫ diagonalRow f = comparisonTrace k p.iso V (f ≫ g) • 𝟙 (𝟙_ C) := by
  rw [diagonalColumn_row, ← p.isTraceSpherical_of_isSpherical k hp,
    PivotalStructure.leftTrace, pivotalEndTrace_cyclic, pivotalEndTrace, quantumDimension_asHom k]
  rfl

theorem diagonalTest_pair (hp : p.IsSpherical) (f g : V ⟶ V) :
    (λ_ (𝟙_ C)).inv ≫ (dualTestColumn (diagonalRow f) ⊗ₘ diagonalColumn p g) ≫
      ε_ ((Vᘁ : C) ⊗ V) (((Vᘁ : C) ⊗ V)ᘁ) =
      comparisonTrace k p.iso V (f ≫ g) • 𝟙 (𝟙_ C) := by
  rw [dualTestColumn_pair, diagonalColumn_row_trace k p hp]

/-- The diagonal action of the test column, after evaluation, is scalar on
every pair of arguments. -/
theorem nestedEvaluation_diagonalTest (hp : p.IsSpherical) (f g : V ⟶ V)
    (e : A ⊗ A' ⟶ 𝟙_ C) :
    (((λ_ A).inv ≫ dualTestColumn (diagonalRow f) ▷ A) ⊗ₘ
      ((ρ_ A').inv ≫ A' ◁ diagonalColumn p g)) ≫ nestedEvaluation ((Vᘁ : C) ⊗ V) e =
      comparisonTrace k p.iso V (f ≫ g) • e := by
  rw [nestedEvaluation_columns, diagonalTest_pair k p hp, Linear.comp_smul, Category.comp_id]

end Fusion
end CatLib.Frobenius
