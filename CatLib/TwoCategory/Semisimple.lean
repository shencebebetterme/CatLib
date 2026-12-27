/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:58:33 +08:00
-/
module

public import CatLib.TwoCategory.Linear
public import CatLib.TwoCategory.Adjoints
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # Endomorphism categories of locally semisimple bicategories

Douglas–Reutter, §1.2. The proof uses local finite semisimplicity and
adjoints. Splittings of condensations and finiteness of the set of object
classes play no role in this local assertion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory

/-- Each hom category is finite abelian and every 1-cell is a finite
biproduct of simple 1-cells. Whiskering is bilinear over `k`. -/
class LocallyFiniteSemisimple (k : Type*) [Field k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] : Prop
    extends LocallyLinear k B where
  finite (X Y : B) : FiniteAbelianCategory k (X ⟶ Y)
  semisimple {X Y : B} (f : X ⟶ Y) : IsFiniteSemisimple f

variable {B : Type*} [Bicategory B]

/-- Simplicity of an object means simplicity of its identity 1-cell. -/
abbrev SimpleObject [∀ X Y : B, Limits.HasZeroMorphisms (X ⟶ Y)] (X : B) : Prop :=
  Simple (𝟙 X)

variable [∀ X Y : B, Abelian (X ⟶ Y)]
variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- The category of loops on any object is multifusion. Horizontal
composition is its tensor product and adjunctions supply both duals. -/
theorem end_isMultifusion (X : B) :
    letI := endRigid X
    IsMultifusionCategory k (X ⟶ X) := by
  let := endRigid X
  let := LocallyFiniteSemisimple.finite (k := k) X X
  exact { (inferInstance : FiniteAbelianCategory k (X ⟶ X)),
          (inferInstance : MonoidalLinear k (X ⟶ X)) with
          semisimple := LocallyFiniteSemisimple.semisimple (k := k) }

/-- For a simple object over a splitting field, `End (𝟙 X) ≃ₐ[k] k`
upgrades the endomorphism category to fusion. -/
theorem end_isFusion_of_split (X : B) [SimpleObject X] (h : IsSplit k (X ⟶ X)) :
    letI := endRigid X
    IsFusionCategory k (X ⟶ X) := by
  let := endRigid X
  exact { end_isMultifusion k X with unit_scalars := h (𝟙 X) }

/-- Over an algebraically closed field every simple object has fusion endomorphisms. -/
theorem end_isFusion [IsAlgClosed k] (X : B) [SimpleObject X] :
    letI := endRigid X
    IsFusionCategory k (X ⟶ X) := by
  let := LocallyFiniteSemisimple.finite (k := k) X X
  exact end_isFusion_of_split k X (split_of_isAlgClosed _ k)

/-- A bundled CatLib multifusion structure on the original hom category. -/
@[instance_reducible] def endMultifusion (X : B) : MultifusionCategory k (X ⟶ X) := by
  let := endRigid X
  let := end_isMultifusion k X
  exact MultifusionCategory.ofExisting k _

/-- A bundled CatLib fusion structure for the loops on a simple object. -/
@[instance_reducible] def endFusion [IsAlgClosed k] (X : B) [SimpleObject X] :
    FusionCategory k (X ⟶ X) := by
  let := endRigid X
  let := end_isFusion k X
  exact FusionCategory.ofExisting k _

end CatLib.TwoCategory
