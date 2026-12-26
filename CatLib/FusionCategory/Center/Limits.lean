/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Linear

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-! # Computing limits of central objects

A limit preserved by tensoring on both sides lifts to the center. The
two limiting cones determine the half-braiding on the limit. In a rigid
category the tensor adjunctions supply preservation for every shape.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Center

open MonoidalCategory Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {J C : Type*} [Category* J] [Category* C] [MonoidalCategory C]

section
variable [∀ U : C, PreservesLimitsOfShape J (tensorLeft U)]
    [∀ U : C, PreservesLimitsOfShape J (tensorRight U)]
    (D : J ⥤ Center C) (c : Cone (D ⋙ forget C)) (h : IsLimit c)

/-- Tensoring the underlying diagram on the right and left gives naturally isomorphic diagrams. -/
def diagramHalfBraiding (U : C) :
    (D ⋙ forget C) ⋙ tensorRight U ≅ (D ⋙ forget C) ⋙ tensorLeft U :=
  NatIso.ofComponents (fun j => (D.obj j).2.β U) fun i => (D.map i).comm U

/-- Left tensoring preserves the underlying limit. -/
def leftLimit (U : C) : IsLimit ((tensorLeft U).mapCone c) :=
  isLimitOfPreserves (tensorLeft U) h

/-- Right tensoring preserves the underlying limit. -/
def rightLimit (U : C) : IsLimit ((tensorRight U).mapCone c) :=
  isLimitOfPreserves (tensorRight U) h

/-- The half-braiding isomorphism on the point of the limiting cone. -/
def limitBraidingIso (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt :=
  (rightLimit D c h U).conePointsIsoOfNatIso (leftLimit D c h U) (diagramHalfBraiding D U)

@[reassoc] theorem limitBraidingIso_π (U : C) (j : J) :
    (limitBraidingIso D c h U).hom ≫ U ◁ (c.π.app j) =
        (c.π.app j) ▷ U ≫ ((D.obj j).2.β U).hom :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ _

/-- The half-braiding on an underlying limit is determined by its composites with the projections. -/
def limitHalfBraiding : HalfBraiding c.pt where
  β := limitBraidingIso D c h
  naturality {U V} f := by
    apply (leftLimit D c h V).hom_ext
    intro j
    change _ ≫ V ◁ c.π.app j = _ ≫ V ◁ c.π.app j
    simp only [Category.assoc, limitBraidingIso_π]
    erw [← whisker_exchange f (c.π.app j), limitBraidingIso_π_assoc,
      whisker_exchange_assoc (c.π.app j) f, HalfBraiding.naturality]
  monoidal U V := by
    apply (leftLimit D c h (U ⊗ V)).hom_ext
    intro j
    change _ ≫ (U ⊗ V) ◁ c.π.app j = _ ≫ (U ⊗ V) ◁ c.π.app j
    simp only [Category.assoc, limitBraidingIso_π, HalfBraiding.monoidal]
    rw [← associator_inv_naturality_right]
    erw [← whiskerLeft_comp_assoc, limitBraidingIso_π, whiskerLeft_comp]
    simp only [Category.assoc]
    erw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, limitBraidingIso_π,
      comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc]
    rfl

/-- The projections of the underlying limit lift to morphisms in the center. -/
def centralLimitCone : Cone D where
  pt := ⟨c.pt, limitHalfBraiding D c h⟩
  π := {
    app := fun j => ⟨c.π.app j, fun U => (limitBraidingIso_π D c h U j).symm⟩
    naturality := fun _ _ i => Center.ext _ _ (by simpa [Functor.const] using (c.w i).symm) }

/-- A universal factorization in the base category intertwines the half-braidings. -/
def centralLimitConeIsLimit : IsLimit (centralLimitCone D c h) where
  lift s := ⟨h.lift ((forget C).mapCone s), fun U => by
    apply (leftLimit D c h U).hom_ext
    intro j
    change _ ≫ U ◁ c.π.app j = _ ≫ U ◁ c.π.app j
    change (_ ▷ U ≫ (limitBraidingIso D c h U).hom) ≫ _ = _
    simp only [Category.assoc, limitBraidingIso_π, ← comp_whiskerRight_assoc, h.fac,
      ← whiskerLeft_comp]
    exact (s.π.app j).comm U⟩
  fac s j := Center.ext _ _ (h.fac ((forget C).mapCone s) j)
  uniq s m hm := Center.ext _ _ (h.uniq ((forget C).mapCone s) m.f fun j =>
    congrArg Hom.f (hm j))

/-- The forgetful functor from the Drinfeld center creates limits preserved by tensoring. -/
@[instance_reducible] def TensorLimits.creates : CreatesLimit D (forget C) :=
  createsLimitOfReflectsIso fun c h => {
    liftedCone := centralLimitCone D c h
    validLift := Cone.ext (Iso.refl _) (by intros; simp [centralLimitCone])
    makesLimit := centralLimitConeIsLimit D c h }

end

variable [RigidCategory C]

/-- In a rigid category both tensor functors are right adjoints. -/
instance (D : J ⥤ Center C) : CreatesLimit D (forget C) := by
  letI (U : C) := (tensorLeftAdjunction U Uᘁ).isRightAdjoint
  letI (U : C) := (tensorRightAdjunction (ᘁU) U).isRightAdjoint
  exact TensorLimits.creates D

instance [HasLimitsOfShape J C] : HasLimitsOfShape J (Center C) where
  has_limit D := hasLimit_of_created D (forget C)

instance : CreatesLimitsOfShape J (forget C) where

instance [HasFiniteLimits C] : HasFiniteLimits (Center C) where
  out _ _ _ := inferInstance

instance [HasFiniteLimits C] : PreservesFiniteLimits (forget C) where
  preservesFiniteLimits _ _ _ := inferInstance

end CategoryTheory.Center
