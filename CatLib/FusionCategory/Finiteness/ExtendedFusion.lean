/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:22:21 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.ScalarExtension
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.TensorCategory.Braided.Fusion

/-! # Fusion categories after scalar extension

A split family of simple generators remains a complete family with its
original labels. In particular, the extended category is abelian, finite
semisimple and rigid with a simple unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] linear Abelian.hasFiniteBiproducts

universe u
variable {K : Type u} (L : Type u) [Field K] [Field L] [Algebra K L]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory K C]
    {I : Type u} [Finite I] (d : SchurGenerators K I C)
local notation "D" => ScalarExtension K L C
local notation "F" => of K L C

def gradedEquivalence : D ≌ GradedVec L I :=
  (Mat_.equivalenceSelfOfHasFiniteBiproducts D).symm.trans
    (generators L d).gradedEquivalence

instance gradedAdditive : (gradedEquivalence L d).functor.Additive :=
  inferInstanceAs ((Mat_.embedding D) ⋙ (generators L d).gradedEquivalence.functor).Additive

instance gradedLinear : (gradedEquivalence L d).functor.Linear L :=
  inferInstanceAs (((Mat_.embedding D) ⋙ (generators L d).gradedEquivalence.functor).Linear L)

/-- Extension of scalars preserves split fusion categories. -/
@[instance_reducible] def fusion (d : SchurGenerators K I C) : FusionCategory L D := by
  let E := gradedEquivalence L d
  letI : Abelian D := abelianOfEquivalence E.functor
  letI := FiniteAbelianCategory.ofLinearEquivalence L E
  letI := monoidalLinear (C := C) (K := K) (L := L)
  letI : IsMultitensorCategory L D := {}
  letI := FiniteAbelianCategory.finite_simples (k := L) (C := D)
  letI := IsFusionCategory.ofSemisimple L D
    (isFiniteSemisimple_of_equivalence E (GradedVec.semisimple L))
    (scalars L (IsTensorCategory.unit_scalars (k := K) (C := C)))
  exact FusionCategory.ofExisting L D

/-- The original simple labels, now in the extended category. -/
def simpleEquiv : letI := fusion L d
    I ≃ SimpleClass D := by
  letI := fusion L d
  exact (GradedVec.simpleClassEquiv L).trans
    (SimpleClass.equivOfEquivalence (gradedEquivalence L d)).symm

/-- The representatives of these classes are the extensions of the
chosen simple generators. -/
def repIso (i : I) : letI := fusion L d
    (simpleEquiv L d i).rep ≅ (F).obj (d.obj i) := by
  letI := fusion L d
  let E := gradedEquivalence L d
  exact SimpleClass.mapRepIso E.inverse (GradedVec.simpleClassEquiv L i) ≪≫
    E.inverse.mapIso (SimpleClass.repOfIso (GradedVec.line L i) ≪≫
      ((generators L d).gradedEmbeddingIso i).symm) ≪≫ (E.unitIso.app _).symm

/-- Scalar extension does not change Hom dimensions. -/
theorem finrank (X Y : C) :
    Module.finrank L ((F).obj X ⟶ (F).obj Y) = Module.finrank K (X ⟶ Y) := by
  change Module.finrank L (L ⊗[K] (X ⟶ Y)) = _
  exact Module.finrank_baseChange ..

end CatLib.ScalarExtension
