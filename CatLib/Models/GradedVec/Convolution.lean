/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Convolution on graded modules

In degree `g`, the convolution is the coproduct of the tensor products in degrees
`a` and `b` with `a * b = g`. Mathlib expresses the same indexing law additively.
Its graded associator and unitors supply the monoidal coherence.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GradedObject.Monoidal

namespace CatLib.GradedVec

universe u
variable (k G : Type u) [CommRing k] [Monoid G]

/-- The components of a discrete diagram, indexed additively for Mathlib's convolution. -/
abbrev family (X : Discrete G ⥤ ModuleCat.{u} k) :
    GradedObject (Additive G) (ModuleCat.{u} k) := fun g ↦ X.obj ⟨g.toMul⟩

/-- Convolution of all graded modules, before imposing finiteness conditions.
This monoidal structure is selected locally because diagrams also have a pointwise tensor. -/
@[instance_reducible] def diagramConvolution : MonoidalCategory (Discrete G ⥤ ModuleCat.{u} k) := by
  classical
  let e : GradedObject (Additive G) (ModuleCat.{u} k) ≌ (Discrete G ⥤ ModuleCat.{u} k) :=
    piEquivalenceFunctorDiscrete G (ModuleCat k)
  exact Monoidal.transport e

attribute [local instance] diagramConvolution

variable {k G}

/-- Include the homogeneous tensor of two components in degree `a * b`. -/
def convolutionι (X Y : Discrete G ⥤ ModuleCat.{u} k) (a b g : G) (h : a * b = g) :
    X.obj ⟨a⟩ ⊗ Y.obj ⟨b⟩ ⟶ (X ⊗ Y).obj ⟨g⟩ :=
  ιTensorObj (family k G X) (family k G Y) a b g h

/-- Morphisms out of a convolution component are determined on homogeneous tensors. -/
theorem convolution_ext {X Y : Discrete G ⥤ ModuleCat.{u} k} {g : G} {V : ModuleCat k}
    {f f' : (X ⊗ Y).obj ⟨g⟩ ⟶ V}
    (h : ∀ a b (hab : a * b = g), convolutionι X Y a b g hab ≫ f =
      convolutionι X Y a b g hab ≫ f') : f = f' :=
  tensorObj_ext (X₁ := family k G X) (X₂ := family k G Y) f f' h

@[reassoc (attr := simp)]
theorem convolutionι_whiskerLeft (X : Discrete G ⥤ ModuleCat.{u} k) {Y Z}
    (f : Y ⟶ Z) (a b g : G) (h : a * b = g) :
    convolutionι X Y a b g h ≫ (X ◁ f).app ⟨g⟩ =
      (X.obj ⟨a⟩ ◁ f.app ⟨b⟩) ≫ convolutionι X Z a b g h := by
  rw [← id_tensorHom]
  exact ι_tensorHom (𝟙 (family k G X))
    (show family k G Y ⟶ family k G Z from fun i ↦ f.app ⟨i.toMul⟩) a b g h

@[reassoc (attr := simp)]
theorem convolutionι_whiskerRight {X Y : Discrete G ⥤ ModuleCat.{u} k}
    (f : X ⟶ Y) (Z : Discrete G ⥤ ModuleCat.{u} k) (a b g : G) (h : a * b = g) :
    convolutionι X Z a b g h ≫ (f ▷ Z).app ⟨g⟩ =
      (f.app ⟨a⟩ ▷ Z.obj ⟨b⟩) ≫ convolutionι Y Z a b g h := by
  rw [← tensorHom_id]
  exact ι_tensorHom
    (show family k G X ⟶ family k G Y from fun i ↦ f.app ⟨i.toMul⟩) (𝟙 (family k G Z)) a b g h

variable (k G)

/-- Convolution distributes over addition of graded maps on either side. -/
theorem diagramConvolutionPreadditive : MonoidalPreadditive (Discrete G ⥤ ModuleCat.{u} k) where
  whiskerLeft_zero := by
    intro X Y Z
    apply NatTrans.ext
    funext ⟨g⟩
    apply convolution_ext
    intros
    simp
  zero_whiskerRight := by
    intro X Y Z
    apply NatTrans.ext
    funext ⟨g⟩
    apply convolution_ext
    intros
    simp
  whiskerLeft_add := by
    intro X Y Z f f'
    apply NatTrans.ext
    funext ⟨g⟩
    apply convolution_ext
    intros
    simp [Preadditive.comp_add, Preadditive.add_comp]
  add_whiskerRight := by
    intro X Y Z f f'
    apply NatTrans.ext
    funext ⟨g⟩
    apply convolution_ext
    intros
    simp [Preadditive.comp_add, Preadditive.add_comp]

attribute [local instance] diagramConvolutionPreadditive

/-- Tensoring graded maps with an identity commutes with scalar multiplication. -/
theorem diagramConvolutionLinear : MonoidalLinear k (Discrete G ⥤ ModuleCat.{u} k) where
  whiskerLeft_smul := by
    intro X Y Z r f
    apply NatTrans.ext
    funext ⟨g⟩
    apply convolution_ext
    intros
    simp
  smul_whiskerRight := by
    intro r Y Z f X
    apply NatTrans.ext
    funext ⟨g⟩
    apply convolution_ext
    intros
    simp

/-- In degrees other than the monoid identity, the convolution unit is zero. -/
theorem convolutionUnit_isZero (g : G) (hg : g ≠ 1) :
    IsZero ((𝟙_ (Discrete G ⥤ ModuleCat.{u} k)).obj ⟨g⟩) := by
  classical
  exact (GradedObject.Monoidal.isInitialTensorUnitApply
    (C := ModuleCat.{u} k) (Additive.ofMul g) hg).isZero

/-- The identity component of the convolution unit is the ground field. -/
def convolutionUnitAtOne : (𝟙_ (Discrete G ⥤ ModuleCat.{u} k)).obj ⟨1⟩ ≅ ModuleCat.of k k := by
  classical
  exact GradedObject.Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat k)

namespace Convolution
/-- Select the tensor operations along with the associator and unitors.
Diagrams also have a pointwise tensor, which has its own direct instance
of `MonoidalCategoryStruct`. -/
scoped instance diagramConvolutionStruct :
    MonoidalCategoryStruct (Discrete G ⥤ ModuleCat.{u} k) :=
  (diagramConvolution k G).toMonoidalCategoryStruct

attribute [scoped instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

end Convolution
end CatLib.GradedVec
