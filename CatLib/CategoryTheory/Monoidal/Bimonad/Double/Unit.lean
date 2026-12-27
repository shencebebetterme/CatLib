/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:44:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Hexagon

/-! # Unit identities for the free relative crossing -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]
namespace Relative
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal]
variable (P : Relative U) (X : C)

section
variable (U)
@[reassoc]
theorem r_right_unit (A : D) :
    r U X A (𝟙_ D) ≫ X ◁ U.map (ρ_ A).hom =
      (X ⊗ U.obj A) ◁ η U ≫ (ρ_ _).hom := by
  have e : μ U A (𝟙_ D) ≫ U.map (ρ_ A).hom = U.obj A ◁ η U ≫ (ρ_ _).hom := by
    rw [Functor.LaxMonoidal.right_unitality U,← whiskerLeft_comp_assoc,η_ε]
    simp
  rw [r,assoc,← whiskerLeft_comp,e,whiskerLeft_comp]
  monoidal

@[reassoc]
theorem l_right_unit (A : D) :
    l U A (𝟙_ D) X ≫ U.obj A ◁ (η U ▷ X ≫ (λ_ X).hom) = U.map (ρ_ A).hom ▷ X := by
  rw [l,whiskerLeft_comp,assoc,← associator_naturality_middle_assoc,triangle,
    ← comp_whiskerRight,← comp_whiskerRight,Functor.OplaxMonoidal.right_unitality_hom]

@[reassoc]
theorem r_left_unit (A : D) :
    (ρ_ X).inv ▷ U.obj A ≫ (X ◁ ε U) ▷ U.obj A ≫ r U X (𝟙_ D) A =
      X ◁ U.map (λ_ A).inv := by
  apply (cancel_mono (X ◁ U.map (λ_ A).hom)).mp
  rw [r,assoc,assoc,assoc,associator_naturality_middle_assoc,← whiskerLeft_comp,
    ← whiskerLeft_comp,← Functor.LaxMonoidal.left_unitality U,triangle,
    ← whiskerLeft_comp,← U.map_comp]
  simp

@[reassoc]
theorem l_left_unit (A : D) :
    l U (𝟙_ D) A X ≫ η U ▷ (U.obj A ⊗ X) ≫ (λ_ _).hom = U.map (λ_ A).hom ▷ X := by
  rw [l,assoc,← associator_naturality_left_assoc,← comp_whiskerRight_assoc,
    ← Functor.OplaxMonoidal.left_unitality_hom,comp_whiskerRight,comp_whiskerRight]
  monoidal
end

def unit : X ⟶ (P X).obj :=
  (ρ_ X).inv ≫ X ◁ ε U ≫ (P X).part.app (𝟙_ D) ≫ η U ▷ (P X).obj ≫ (λ_ _).hom

variable [∀ A : D, HasRightDual (U.obj A)]
local notation "Z" => Universal.obj (P X)

theorem crossing_unit :
    P.crossing X (𝟙_ D) ≫ η U ▷ Z ≫ (λ_ Z).hom = Z ◁ η U ≫ (ρ_ Z).hom := by
  apply P.tensor_ext X
  intro A
  rw [whiskerLeft_comp,P.cross_assoc,l_right_unit,← P.part_nat,
    ← assoc,r_right_unit,assoc]
  erw [← rightUnitor_naturality ((P X).part.app A),whisker_exchange_assoc]
  monoidal

@[reassoc]
theorem unit_crossing (A : D) :
    P.unit X ▷ U.obj A ≫ P.crossing X A = (P X).part.app A := by
  let I := 𝟙_ D
  calc
    _ = (ρ_ X).inv ▷ U.obj A ≫ (X ◁ ε U) ▷ U.obj A ≫
        (P X).part.app I ▷ U.obj A ≫ (α_ _ _ _).hom ≫ U.obj I ◁ P.crossing X A ≫
          η U ▷ (U.obj A ⊗ Z) ≫ (λ_ _).hom := by
      rw [whisker_exchange_assoc,unit]
      dsimp only [I]
      monoidal
    _ = _ := by
      dsimp only [I]
      rw [P.cross_assoc,l_left_unit,r_left_unit_assoc,P.part_nat_assoc,
        ← comp_whiskerRight,← U.map_comp]
      simp

end Relative
end CatLib.HopfDouble
