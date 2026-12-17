/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:10:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReassociationUnit
public import CatLib.CategoryTheory.Monoidal.SemigroupalRigidity
public import CatLib.FusionCategory.Grading.Realization
public import CatLib.TensorCategory.Extension.BalancedObstruction

/-! # From a pentagon correction to a fusion extension

A fixed neutral category `B` maps into the homogeneous pieces by a
fully faithful tensorator. An initial associator is only required to agree
with this tensorator on `B`. A solution of the pentagon automatically has
`j 1 1 1 = 1`. This keeps the neutral category fixed. Cancellation of the
tensor unit gives the unit constraints on all degrees.

See ENO, *Fusion categories and homotopy theory*, §§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.GradedStructure
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {H : Type (u+1)}
  [Category.{u} H] [Preadditive H] [Linear k H] {A : TensorReassociation H}
  (D : A.GradedStructure k G) (B : Type (u+1)) [Category.{u} B] [FusionCategory k B]

/-- A realization of `B` as the neutral piece of the graded tensor bifunctor.
Only the associator on the image of `B` is constrained. -/
structure NeutralTensor where
  base : B ⥤ H
  [additive : base.Additive]
  [linear : base.Linear k]
  ff : base.FullyFaithful
  neutral (X : B) : D.grade (base.obj X) = 1
  exhaustive (X : H) : D.grade X = 1 → base.essImage X
  μ (X Y : B) : A.tensor (base.obj X) (base.obj Y) ≅ base.obj (X ⊗ Y)
  natural {X Y X' Y' : B} (f : X ⟶ Y) (g : X' ⟶ Y') :
    A.map (base.map f) (base.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ base.map (f ⊗ₘ g)
  associativity (X Y Z : B) :
    A.right (μ X Y).hom (base.obj Z) ≫ (μ (X ⊗ Y) Z).hom ≫ base.map (α_ X Y Z).hom =
      A.α (base.obj X) (base.obj Y) (base.obj Z) ≫ A.left (base.obj X) (μ Y Z).hom ≫
        (μ X (Y ⊗ Z)).hom

attribute [instance] NeutralTensor.additive NeutralTensor.linear

/-- Finite homogeneous pieces with the neutral tensor product prescribed by `B`.
The remaining associators need not satisfy the pentagon. The two cancellation
maps express the unit action, and `cover` expresses dominance at the unit. -/
structure ExtensionData extends D.NeutralTensor B where
  cancelLeft : (A.tensorLeft (base.obj (𝟙_ B))).FullyFaithful
  cancelRight : (A.tensorRight (base.obj (𝟙_ B))).FullyFaithful
  models (g : G) : GradedAdjoints.FiniteModel.{u,u+1} k
    (GradedAdjoints.fiber D.grade g).FullSubcategory
  cover (g : G) : ∃ X Y : H, D.grade X = g⁻¹ ∧ D.grade Y = g ∧
    Nonempty (Retract (base.obj (𝟙_ B)) (A.tensor X Y))

namespace NeutralTensor
variable {D B} (S : D.NeutralTensor B)

/-- The image of `𝟙_ B` acts by the prescribed neutral multiplication. -/
abbrev unit := S.base.obj (𝟙_ B)

/-- The unit multiplication `U ⊗ U ≅ U`. -/
def unitMul : A.tensor S.unit S.unit ≅ S.unit :=
  S.μ _ _ ≪≫ S.base.mapIso (λ_ (𝟙_ B))

theorem unit_scalars : Function.Bijective (algebraMap k (End S.unit)) :=
  (bijective_algebraMap_end_map_iff k S.base S.ff (𝟙_ B)).mpr
    (IsTensorCategory.unit_scalars (k := k) (C := B))

end NeutralTensor

namespace ExtensionData
variable {D B} (S : D.ExtensionData B) (j : D.Correction)

include S in
/-- The pentagon on the neutral unit forces `j(1,1,1) = 1`. The correction
therefore leaves the entire prescribed neutral associator unchanged. -/
theorem correction_unit : j.val 1 1 1 = 1 := by
  have e : A.α S.unit S.unit S.unit ≫ A.left S.unit S.unitMul.hom =
      A.right S.unitMul.hom S.unit :=
    A.unit_associative_of_functor S.base S.μ S.natural S.associativity
  have p := (D.rescale j.val).unit_associative (D.rescaled j.val).iso j.property
    S.unitMul S.cancelLeft S.cancelRight
  change (j.val (D.grade S.unit) (D.grade S.unit) (D.grade S.unit) • A.α S.unit S.unit S.unit) ≫
    A.left S.unit S.unitMul.hom = A.right S.unitMul.hom S.unit at p
  have h : D.grade S.unit = 1 := S.neutral _
  rw [h, Linear.units_smul_comp, e] at p
  have nz : A.right S.unitMul.hom S.unit ≠ 0 := by
    intro eq
    have q : S.unitMul.hom = 0 := S.cancelRight.map_injective (eq.trans (D.map_zero_left _).symm)
    apply one_ne_zero (α := k)
    apply S.unit_scalars.injective
    rw [map_one, map_zero]
    exact End.ext (show 𝟙 S.unit = 0 by rw [← S.unitMul.inv_hom_id, q, comp_zero])
  apply Units.ext
  exact smul_left_injective k nz (p.trans (one_smul k _).symm)

/-- Homogeneous objects with the associator scaled by `j`. -/
def Corrected (_ : D.ExtensionData B) (_ : D.Correction) := H

instance : Category.{u} (S.Corrected j) := inferInstanceAs (Category.{u} H)
instance : Preadditive (S.Corrected j) := inferInstanceAs (Preadditive H)
instance : Linear k (S.Corrected j) := inferInstanceAs (Linear k H)

instance : MonoidalCategory (S.Corrected j) :=
  (D.rescale j.val).monoidalOfUnit (D.rescaled j.val).iso j.property
    S.unitMul S.cancelLeft S.cancelRight

instance : MonoidalPreadditive (S.Corrected j) where
  whiskerLeft_zero := D.map_zero_right _
  zero_whiskerRight := D.map_zero_left _
  whiskerLeft_add f g := D.map_add' _ f g
  add_whiskerRight f g := D.map_add f g _

instance : MonoidalLinear k (S.Corrected j) where
  whiskerLeft_smul _ {_ _} r f := D.map_smul' r _ f
  smul_whiskerRight r {_ _} f _ := D.map_smul r f _

/-- The specified tensor functor on the neutral component after correction. -/
def neutralFunctor : B ⥤ S.Corrected j := S.base

instance : (S.neutralFunctor j).Additive := S.additive
instance : (S.neutralFunctor j).Linear k := S.linear
instance : (S.neutralFunctor j).Full := S.ff.full
instance : (S.neutralFunctor j).Faithful := S.ff.faithful

theorem corrected_associativity (X Y Z : B) :
    A.right (S.μ X Y).hom (S.base.obj Z) ≫ (S.μ (X ⊗ Y) Z).hom ≫ S.base.map (α_ X Y Z).hom =
      (D.rescale j.val).α (S.base.obj X) (S.base.obj Y) (S.base.obj Z) ≫
        A.left (S.base.obj X) (S.μ Y Z).hom ≫ (S.μ X (Y ⊗ Z)).hom := by
  rw [D.rescale_α, S.neutral, S.neutral, S.neutral, S.correction_unit, one_smul]
  exact S.associativity X Y Z

instance : (S.neutralFunctor j).Monoidal :=
  (coreMonoidalOfAssociativity (S.neutralFunctor j) (Iso.refl _) S.μ S.natural
    (S.corrected_associativity j)).toMonoidal

/-- The corrected system meets the hypotheses of fusion reconstruction,
using the neutral category for duals and the finite pieces for adjoints. -/
def system : HomogeneousSystem k G (S.Corrected j) where
  degree := D.grade
  mul := D.grade_tensor
  orthogonal := D.orthogonal
  models := S.models
  unit := S.unit_scalars
  right X hx := SemigroupalRigidity.rightOfMem (S.neutralFunctor j) ⟨Iso.refl _⟩
    S.μ S.natural (S.corrected_associativity j) (S.exhaustive X hx)
  left X hx := SemigroupalRigidity.leftOfMem (S.neutralFunctor j) ⟨Iso.refl _⟩
    S.μ S.natural (S.corrected_associativity j) (S.exhaustive X hx)
  cover := S.cover

end ExtensionData
end CatLib.TensorReassociation.GradedStructure
