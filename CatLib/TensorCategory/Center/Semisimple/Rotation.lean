/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Linearity
public import CatLib.TensorCategory.Center.PivotalCategory
public import CatLib.TensorCategory.PartialTrace.Families
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-!
# Rotations of the morphisms out of an object of the Drinfeld centre

For an object `X` of the centre of a pivotal category and a morphism `φ` that carries a block `U`
from one side of `W` to the other, the morphisms `X ⟶ W` of `C` are rotated by letting `U` pass `X`
by the half-braiding and closing it up. The adjoint of the backward rotation for the trace pairing
rotates the morphisms `W ⟶ X`.
-/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory.Center
open CategoryTheory.Center

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The rotation of the morphisms `X ⟶ W` that closes up `U` on the left. -/
def blockForward (X : Center C) {U W : C} (φ : W ⊗ U ⟶ U ⊗ W) :
    Module.End k (X.1 ⟶ W) where
  toFun f := leftPartialTrace U ((X.2.β U).inv ≫ f ▷ U ≫ φ)
  map_add' f g := by simp [leftPartialTrace]
  map_smul' r f := by simp [leftPartialTrace]

/-- The rotation of the morphisms `X ⟶ W` that closes up `U` on the right. -/
def blockBackward (X : Center C) {U W : C} (φ : U ⊗ W ⟶ W ⊗ U) :
    Module.End k (X.1 ⟶ W) where
  toFun f := rightPartialTrace U ((X.2.β U).hom ≫ U ◁ f ≫ φ)
  map_add' f g := by simp [rightPartialTrace]
  map_smul' r f := by simp [rightPartialTrace]

/-- The rotation of the morphisms `W ⟶ X` adjoint to `blockBackward`. -/
def blockCorotation (X : Center C) {U W : C} (φ : U ⊗ W ⟶ W ⊗ U) :
    Module.End k (W ⟶ X.1) where
  toFun g := leftPartialTrace U (φ ≫ g ▷ U ≫ (X.2.β U).hom)
  map_add' f g := by simp [leftPartialTrace]
  map_smul' r f := by simp [leftPartialTrace]

variable {k}

/-- The corotation is natural in the object of the centre. -/
theorem blockCorotation_naturality {X X' : Center C} {U W : C} (φ : U ⊗ W ⟶ W ⊗ U)
    (g : W ⟶ X.1) (f : X ⟶ X') :
    blockCorotation k X' φ (g ≫ f.f) = blockCorotation k X φ g ≫ f.f := by
  change leftPartialTrace U _ = leftPartialTrace U _ ≫ f.f
  rw [← Category.id_comp (leftPartialTrace U (φ ≫ g ▷ U ≫ (X.2.β U).hom) ≫ f.f),
    ← leftPartialTrace_naturality]
  simp [f.comm U]

/-- The backward rotation and the corotation are adjoint for the pairing by the trace. -/
theorem catTrace_blockBackward_comp [TraceSpherical C] (X : Center C) {U W : C}
    (φ : U ⊗ W ⟶ W ⊗ U) (f : X.1 ⟶ W) (g : W ⟶ X.1) :
    ChosenPivotal.leftTrace (blockBackward k X φ f ≫ g) = ChosenPivotal.leftTrace (f ≫ blockCorotation k X φ g) := by
  calc
    ChosenPivotal.leftTrace (blockBackward k X φ f ≫ g)
      = ChosenPivotal.leftTrace (rightPartialTrace U (((X.2.β U).hom ≫ U ◁ f ≫ φ) ≫ g ▷ U)) := by
        have h := rightPartialTrace_naturality (𝟙 X.1) ((X.2.β U).hom ≫ U ◁ f ≫ φ) g
        simp only [id_whiskerRight, Category.id_comp] at h
        rw [h]; rfl
    _ = ChosenPivotal.leftTrace ((X.2.β U).hom ≫ U ◁ f ≫ φ ≫ g ▷ U) := by
        rw [← catTrace_tensor_eq]; simp only [Category.assoc]
    _ = ChosenPivotal.leftTrace (U ◁ f ≫ φ ≫ g ▷ U ≫ (X.2.β U).hom) := by
        rw [ChosenPivotal.leftTrace_comp_comm]; simp only [Category.assoc]
    _ = ChosenPivotal.leftTrace (f ≫ blockCorotation k X φ g) := by
        rw [ChosenPivotal.trace_eq, ChosenPivotal.trace_eq, rightCatTrace_tensor_eq]
        congr 1
        have h := leftPartialTrace_naturality f (φ ≫ g ▷ U ≫ (X.2.β U).hom) (𝟙 X.1)
        simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
        rw [h]; rfl

end CatLib.FusionCategory.Center
