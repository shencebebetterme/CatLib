/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.Grothendieck
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Double duals, pivotal structures and quantum traces (EGNO §§4.7–4.8) -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- EGNO's left quantum trace closes a morphism `a : X ⟶ X**` with the pairing.
Their starred dual (evaluation `X* ⊗ X ⟶ 𝟙`) is written `Xᘁ` in Mathlib. -/
def leftQuantumTrace {X : C} [HasRightDual X] [HasRightDual (HasRightDual.rightDual X)] (a : X ⟶ (HasRightDual.rightDual (HasRightDual.rightDual X))) :
    End (𝟙_ C) :=
  End.of (η_ X Xᘁ ≫ a ▷ Xᘁ ≫ ε_ Xᘁ (HasRightDual.rightDual (HasRightDual.rightDual X)))

/-- The right quantum trace uses the opposite choice of dual and closes `a` on the left. -/
def rightQuantumTrace {X : C} [HasLeftDual X] [HasLeftDual (ᘁX)] (a : X ⟶ ᘁ(ᘁX)) :
    End (𝟙_ C) :=
  End.of (η_ (ᘁX) X ≫ (ᘁX) ◁ a ≫ ε_ (ᘁ(ᘁX)) (ᘁX))

variable [RightRigidCategory C]

/-- Double application of the contravariant right mate yields an endofunctor on `C`. -/
def doubleDual (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    C ⥤ C where
  obj X := (HasRightDual.rightDual (HasRightDual.rightDual X))
  map f := rightAdjointMate (rightAdjointMate f)
  map_id _ := by simp [rightAdjointMate_id]
  map_comp _ _ := by simp [comp_rightAdjointMate]

/-- Taking a single dual reverses an isomorphism. -/
def dualIso {X Y : C} (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := rightAdjointMate e.hom
  inv := rightAdjointMate e.inv
  hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

/-- Reversing tensor order twice gives the tensor comparison for the double dual. -/
def doubleDualTensor (X Y : C) :
    (doubleDual C).obj X ⊗ (doubleDual C).obj Y ≅ (doubleDual C).obj (X ⊗ Y) :=
  (rightDualTensorIso Yᘁ Xᘁ).symm ≪≫ dualIso (rightDualTensorIso X Y)

/-- A pivotal structure is a natural isomorphism to the double dual whose components
respect tensor product (4.7.7). For a natural isomorphism tensor compatibility also
implies unit compatibility, as in §2.4. -/
structure PivotalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  /-- The component on each object and naturality in every morphism. -/
  iso : 𝟭 C ≅ doubleDual C
  /-- Tensor compatibility uses the canonical comparison of the two double duals. -/
  tensor : ∀ X Y, iso.hom.app (X ⊗ Y) =
    (iso.hom.app X ⊗ₘ iso.hom.app Y) ≫ (doubleDualTensor X Y).hom

/-- The pivotal dimension of `X` is the quantum trace of the pivotal isomorphism on `X`. -/
def PivotalStructure.dim (p : PivotalStructure C) (X : C) : End (𝟙_ C) :=
  leftQuantumTrace (p.iso.hom.app X)

/-- Sphericity in Definition 4.7.14 requires equality of the pivotal dimensions of an
object and its dual. -/
def PivotalStructure.IsSpherical (p : PivotalStructure C) : Prop :=
  ∀ X : C, p.dim X = p.dim Xᘁ

/-- Question 4.8.3, first part, for a given semisimple tensor category `C`. -/
def AdmitsPivotalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Prop := Nonempty (PivotalStructure C)

/-- Question 4.8.3, second part, for a given semisimple tensor category `C`. -/
def AdmitsSphericalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Prop := ∃ p : PivotalStructure C, p.IsSpherical

section FusionDimension

variable {D : Type u} [Category.{v} D] [Abelian D] [MonoidalCategory D]
variable (k : Type w) [Field k] [Linear k D] [RigidCategory D] [MonoidalPreadditive D]
variable [IsFusionCategory k D]

/-- The product of the two traces in (7.70), viewed in `k` via the scalar endomorphisms
of the tensor unit. For simple `X` it is the squared norm computed with `e`. -/
def squaredNormOfIso {X : D} (e : X ≅ (doubleDual D).obj X) : k :=
  (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (leftQuantumTrace e.hom) *
    (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (leftQuantumTrace (rightAdjointMate e.inv))

/-- Sum of squared norms over all simple classes, using identifications with their double
duals. The independence of these choices is the assertion preceding Definition 7.21.2. -/
def categoricalDimOfIso (e : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) : k := by
  letI : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass D)
  exact ∑ i, squaredNormOfIso k (e i)

variable [Linear ℂ D] [IsFusionCategory ℂ D]

/-- Definition 9.4.4 for a complex fusion category. The identifications exist by 4.8.1
and (7.70) makes the dimension independent of them. -/
def IsPseudoUnitary (D : Type u) [Category.{v} D] [Abelian D] [MonoidalCategory D]
    [Linear ℂ D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D] : Prop :=
  ∃ e, categoricalDimOfIso (D := D) ℂ e = (fusionGlobalFPDim (C := D) ℂ : ℂ)

end FusionDimension

end CatLib
