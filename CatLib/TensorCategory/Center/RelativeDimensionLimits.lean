/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:52:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeCenterAdjoint
public import CatLib.FusionCategory.Center.Limits
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear

/-!
# Limits in the relative Drinfeld center

For each test object the two diagrams obtained by tensoring the underlying
diagram are naturally isomorphic. Rigidity in the ambient category gives
a comparison of their limit points. The projections detect the relative
hexagon, including its tensorator.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter

open CategoryTheory MonoidalCategory Limits RelativeHalfBraiding
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]

instance : (forget F).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    let : IsIso f.f := hf
    exact (isoMk (X := X) (Y := Y) (asIso f.f) f.comm).isIso_hom

/-- Express the relative hexagon as a single square with the tensorator. -/
@[reassoc] theorem crossTests_tensorator (X : RelativeCenter F) (U V : C) :
    X.1 ◁ (Functor.Monoidal.μIso F U V).hom ≫ (X.2.β (U ⊗ V)).hom =
      (crossTests (X.2.β U) (X.2.β V)).hom ≫ (Functor.Monoidal.μIso F U V).hom ▷ X.1 := by
  simpa [crossTests] using X.2.monoidal U V

variable {J : Type*} [Category* J] (A : J ⥤ RelativeCenter F)

/-- Crossing each object of a diagram with a test object. -/
def diagramCrossing (U : C) :
    (A ⋙ forget F) ⋙ tensorRight (F.obj U) ≅ (A ⋙ forget F) ⋙ tensorLeft (F.obj U) :=
  NatIso.ofComponents (fun j => (A.obj j).2.β U) fun f => (A.map f).comm U

variable (c : Cone (A ⋙ forget F)) (h : IsLimit c)

/-- Left multiplication carries the underlying limit to a limit. -/
def leftLimit (U : D) [HasRightDual U] : IsLimit ((tensorLeft U).mapCone c) := by
  let := (tensorLeftAdjunction U Uᘁ).isRightAdjoint
  exact isLimitOfPreserves (tensorLeft U) h

/-- Right multiplication carries the underlying limit to a limit. -/
def rightLimit (U : D) [HasLeftDual U] : IsLimit ((tensorRight U).mapCone c) := by
  let := (tensorRightAdjunction (ᘁU) U).isRightAdjoint
  exact isLimitOfPreserves (tensorRight U) h

variable [∀ X : C, HasLeftDual (F.obj X)] [∀ X : C, HasRightDual (F.obj X)]

/-- The relative crossing on the point of the limit cone. -/
def limitCrossing (U : C) : c.pt ⊗ F.obj U ≅ F.obj U ⊗ c.pt :=
  (rightLimit A c h (F.obj U)).conePointsIsoOfNatIso
    (leftLimit A c h (F.obj U)) (diagramCrossing A U)

@[reassoc] theorem limitCrossing_π (U : C) (j : J) :
    (limitCrossing A c h U).hom ≫ F.obj U ◁ c.π.app j =
      c.π.app j ▷ F.obj U ≫ ((A.obj j).2.β U).hom :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ _

/-- Naturality and the relative hexagon follow after composing with every projection. -/
def limitHalfBraiding : RelativeHalfBraiding F c.pt where
  β := limitCrossing A c h
  naturality {U V} f := by
    apply (leftLimit A c h (F.obj V)).hom_ext
    intro j
    change _ ≫ F.obj V ◁ c.π.app j = _ ≫ F.obj V ◁ c.π.app j
    simp only [Category.assoc, limitCrossing_π]
    erw [← whisker_exchange (F.map f) (c.π.app j), limitCrossing_π_assoc,
      whisker_exchange_assoc (c.π.app j) (F.map f), RelativeHalfBraiding.naturality]
  monoidal U V := by
    suffices eq : c.pt ◁ (Functor.Monoidal.μIso F U V).hom ≫ (limitCrossing A c h (U ⊗ V)).hom =
        (crossTests (limitCrossing A c h U) (limitCrossing A c h V)).hom ≫
          (Functor.Monoidal.μIso F U V).hom ▷ c.pt by simpa [crossTests] using eq
    apply (leftLimit A c h (F.obj (U ⊗ V))).hom_ext
    intro j
    change _ ≫ F.obj (U ⊗ V) ◁ c.π.app j = _ ≫ F.obj (U ⊗ V) ◁ c.π.app j
    have e := crossTests_comm (c.π.app j) (limitCrossing_π A c h U j).symm
      (limitCrossing_π A c h V j).symm
    simp only [Category.assoc, limitCrossing_π]
    erw [whisker_exchange_assoc (c.π.app j) (Functor.Monoidal.μIso F U V).hom,
      crossTests_tensorator, ← Category.assoc, e, Category.assoc, whisker_exchange]
    rfl

/-- The projections preserve the crossings. -/
def relativeLimitCone : Cone A where
  pt := ⟨c.pt, limitHalfBraiding A c h⟩
  π := {
    app := fun j => ⟨c.π.app j, fun U => (limitCrossing_π A c h U j).symm⟩
    naturality := fun _ j i => Hom.ext ((Category.id_comp (c.π.app j)).trans (c.w i).symm) }

/-- The factorization through an underlying limit automatically preserves the crossings. -/
def relativeLimitConeIsLimit : IsLimit (relativeLimitCone A c h) where
  lift s := ⟨h.lift ((forget F).mapCone s), fun U => by
    apply (leftLimit A c h (F.obj U)).hom_ext
    intro j
    change (_ ▷ F.obj U ≫ (limitCrossing A c h U).hom) ≫ F.obj U ◁ c.π.app j =
      _ ≫ F.obj U ◁ c.π.app j
    simp only [Category.assoc, limitCrossing_π, ← comp_whiskerRight_assoc, h.fac,
      ← whiskerLeft_comp]
    exact (s.π.app j).comm U⟩
  fac s j := Hom.ext (h.fac ((forget F).mapCone s) j)
  uniq s m hm := Hom.ext (h.uniq ((forget F).mapCone s) m.f fun j => congrArg Hom.f (hm j))

instance : CreatesLimit A (forget F) :=
  createsLimitOfReflectsIso fun c h => {
    liftedCone := relativeLimitCone A c h
    validLift := Cone.ext (Iso.refl _) (by intros; simp [relativeLimitCone, forget])
    makesLimit := relativeLimitConeIsLimit A c h }

instance [HasLimitsOfShape J D] : HasLimitsOfShape J (RelativeCenter F) where
  has_limit A := hasLimit_of_created A (forget F)

instance : CreatesLimitsOfShape J (forget F) where

instance [HasFiniteLimits D] : HasFiniteLimits (RelativeCenter F) where
  out _ _ _ := inferInstance

instance [HasFiniteLimits D] : PreservesFiniteLimits (forget F) where
  preservesFiniteLimits _ _ _ := inferInstance

end CatLib.RelativeCenter
