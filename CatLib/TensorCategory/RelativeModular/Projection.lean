/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:38:49 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Projection
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Both projection formulas for the second right adjoint -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category Limits TensorFunctor
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {I : D ⥤ C} (a : F ⊣ I) {G : C ⥤ D} (b : I ⊣ G)

open MonoidalOpposite MonoidalLeftAction Functor.LeftLinear Functor.LaxLeftLinear
open scoped MonoidalLeftAction

section
variable [RightRigidCategory C]

/-- The comparison F(X) ⊗ G(Y) ≅ G(X ⊗ Y) obtained by taking mates twice. -/
def left (X Y : C) : F.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y) := by
  letI := leftAction F
  letI := tensoratorLineator F
  letI := ModuleLineator.strong (C := C) F
  letI := ModuleAdjunction.rightAdjointLinear (C := C) a
  letI := ModuleAdjunction.rightAdjointLinear (C := C) b
  exact μₗIso G X Y

@[reassoc] theorem left_natural {X X' : C} (f : X ⟶ X') (Y : C) :
    F.map f ▷ G.obj Y ≫ (left a b X' Y).hom =
      (left a b X Y).hom ≫ G.map (f ▷ Y) := by
  let := leftAction F
  let := tensoratorLineator F
  let := ModuleLineator.strong (C := C) F
  let := ModuleAdjunction.rightAdjointLinear (C := C) a
  let := ModuleAdjunction.rightAdjointLinear (C := C) b
  exact μₗ_naturality_left G f Y

/-- Equation (4.2). -/
def rightTensor : F ⋙ tensorRight (G.obj (𝟙_ C)) ≅ G :=
  NatIso.ofComponents (fun X => left a b X _ ≪≫ G.mapIso (ρ_ X)) fun f => by
    change F.map f ▷ G.obj _ ≫ (left a b _ _).hom ≫ G.map _ =
      ((left a b _ _).hom ≫ G.map _) ≫ G.map f
    rw [left_natural_assoc, assoc, ← G.map_comp, ← G.map_comp, rightUnitor_naturality]

end
section
variable [LeftRigidCategory C]

def right (X Y : C) : G.obj X ⊗ F.obj Y ≅ G.obj (X ⊗ Y) :=
  (left (reversedAdjunction a) (reversedAdjunction b) (mop Y) (mop X)).unmop

@[reassoc] theorem right_natural {Y Y' : C} (X : C) (f : Y ⟶ Y') :
    G.obj X ◁ F.map f ≫ (right a b X Y').hom =
      (right a b X Y).hom ≫ G.map (X ◁ f) :=
  congrArg Quiver.Hom.unmop
    (left_natural (reversedAdjunction a) (reversedAdjunction b) f.mop (mop X))

/-- The other order of the tensor factors in (4.7). -/
def leftTensor : F ⋙ tensorLeft (G.obj (𝟙_ C)) ≅ G :=
  NatIso.ofComponents (fun X => right a b _ X ≪≫ G.mapIso (λ_ X)) fun f => by
    change G.obj _ ◁ F.map f ≫ (right a b _ _).hom ≫ G.map _ =
      ((right a b _ _).hom ≫ G.map _) ≫ G.map f
    rw [right_natural_assoc, assoc, ← G.map_comp, ← G.map_comp, leftUnitor_naturality]
end

end CatLib.RelativeModular
