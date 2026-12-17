/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:02:08 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-! # Limits and colimits of equivariant objects

Every action functor `T g` is an equivalence. It therefore preserves any
existing limit or colimit, and the equivariant structures on the diagram
induce a canonical structure on the limiting or colimiting object.
There is no finiteness or linearity requirement on the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false

variable {G C J : Type*} [Group G] [Category* C] [Category* J] [CategoricalGroupAction G C]

instance : (forget G C).ReflectsIsomorphisms where
  reflects f hf := by
    let : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.comm).isIso_hom

variable (D : J ⥤ EquivariantObject G C)

/-- The pointwise equivariant isomorphism `T g (U D) ≅ U D` of diagrams. -/
def diagramIso (g : G) : (D ⋙ forget G C) ⋙ act C g ≅ D ⋙ forget G C :=
  NatIso.ofComponents (fun j => (D.obj j).u g) fun f => ((D.map f).comm g).symm

section Limits
variable (c : Cone (D ⋙ forget G C)) (h : IsLimit c)

/-- Comparing the translated limiting cone with the original one
gives the action isomorphism on the limit. -/
def limitAction (g : G) : (act C g).obj c.pt ≅ c.pt :=
  (isLimitOfPreserves (act C g) h).conePointsIsoOfNatIso h (diagramIso D g)

@[reassoc] theorem limitAction_π (g : G) (j : J) :
    (limitAction D c h g).hom ≫ c.π.app j =
      (act C g).map (c.π.app j) ≫ ((D.obj j).u g).hom :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ _

/-- Lift a limit of the underlying diagram to an equivariant cone. -/
def limitCone : Cone D where
  pt := {
    obj := c.pt
    u := limitAction D c h
    mul g l := by
      apply h.hom_ext
      intro j
      rw [Category.assoc, Category.assoc, limitAction_π, limitAction_π,
        ← Category.assoc, ← Functor.map_comp, limitAction_π, Functor.map_comp,
        Category.assoc, (D.obj j).mul]
      erw [← (mulIso C g l).hom.naturality_assoc (c.π.app j)]
      rfl }
  π := {
    app := fun j => ⟨c.π.app j, fun g => limitAction_π D c h g j⟩
    naturality := fun _ _ i => Hom.ext (by simpa [Functor.const] using (c.w i).symm) }

/-- The universal lift in the base category intertwines all `T g`. -/
def limitConeIsLimit : IsLimit (limitCone D c h) where
  lift s := ⟨h.lift ((forget G C).mapCone s), fun g => by
    apply h.hom_ext
    intro j
    change (_ ≫ _) ≫ _ = (_ ≫ (limitAction D c h g).hom) ≫ _
    rw [Category.assoc, Category.assoc, h.fac, limitAction_π, ← Category.assoc,
      ← Functor.map_comp, h.fac]
    exact (s.π.app j).comm g⟩
  fac s j := Hom.ext (h.fac ((forget G C).mapCone s) j)
  uniq s m hm := Hom.ext (h.uniq ((forget G C).mapCone s) m.hom fun j => congrArg Hom.hom (hm j))

instance : CreatesLimit D (forget G C) :=
  createsLimitOfReflectsIso fun c h => {
    liftedCone := limitCone D c h
    validLift := Cone.ext (Iso.refl _) (by intros; simp [limitCone])
    makesLimit := limitConeIsLimit D c h }

instance [HasLimitsOfShape J C] : HasLimitsOfShape J (EquivariantObject G C) where
  has_limit D := hasLimit_of_created D (forget G C)

instance : CreatesLimitsOfShape J (forget G C) where

instance [HasFiniteLimits C] : HasFiniteLimits (EquivariantObject G C) where
  out _ _ _ := inferInstance

instance [HasFiniteLimits C] : PreservesFiniteLimits (forget G C) where
  preservesFiniteLimits _ _ _ := inferInstance

end Limits

section Colimits
variable (c : Cocone (D ⋙ forget G C)) (h : IsColimit c)

/-- Comparing the translated colimiting cocone with the original one
gives the action isomorphism on the colimit. -/
def colimitAction (g : G) : (act C g).obj c.pt ≅ c.pt :=
  (isColimitOfPreserves (act C g) h).coconePointsIsoOfNatIso h (diagramIso D g)

@[reassoc] theorem ι_colimitAction (g : G) (j : J) :
    (act C g).map (c.ι.app j) ≫ (colimitAction D c h g).hom =
      ((D.obj j).u g).hom ≫ c.ι.app j :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitOfPreserves (act C g) h)
    h (diagramIso D g) j

/-- Lift a colimit of the underlying diagram to an equivariant cocone. -/
def colimitCocone : Cocone D where
  pt := {
    obj := c.pt
    u := colimitAction D c h
    mul g l := by
      apply (isColimitOfPreserves (act C l ⋙ act C g) h).hom_ext
      intro j
      change (act C g).map ((act C l).map (c.ι.app j)) ≫ _ =
        (act C l ⋙ act C g).map (c.ι.app j) ≫ _
      rw [← Category.assoc, ← Functor.map_comp, ι_colimitAction, Functor.map_comp,
        Category.assoc, ι_colimitAction, ← Category.assoc, (D.obj j).mul]
      erw [(mulIso C g l).hom.naturality_assoc (c.ι.app j)]
      rw [ι_colimitAction, Category.assoc]
      rfl }
  ι := {
    app := fun j => ⟨c.ι.app j, fun g => (ι_colimitAction D c h g j).symm⟩
    naturality := fun _ _ i => Hom.ext (by simpa [Functor.const] using c.w i) }

/-- The colimit descent map is equivariant by its values on the injections. -/
def colimitCoconeIsColimit : IsColimit (colimitCocone D c h) where
  desc s := ⟨h.desc ((forget G C).mapCocone s), fun g => by
    apply (isColimitOfPreserves (act C g) h).hom_ext
    intro j
    change (act C g).map (c.ι.app j) ≫ (colimitAction D c h g).hom ≫ _ =
      (act C g).map (c.ι.app j) ≫ _
    rw [ι_colimitAction_assoc, h.fac, ← Category.assoc, ← Functor.map_comp, h.fac]
    exact (s.ι.app j).comm g⟩
  fac s j := Hom.ext (h.fac ((forget G C).mapCocone s) j)
  uniq s m hm := Hom.ext (h.uniq ((forget G C).mapCocone s) m.hom fun j => congrArg Hom.hom (hm j))

instance : CreatesColimit D (forget G C) :=
  createsColimitOfReflectsIso fun c h => {
    liftedCocone := colimitCocone D c h
    validLift := Cocone.ext (Iso.refl _) (by intros; simp [colimitCocone])
    makesColimit := colimitCoconeIsColimit D c h }

instance [HasColimitsOfShape J C] : HasColimitsOfShape J (EquivariantObject G C) where
  has_colimit D := hasColimit_of_created D (forget G C)

instance : CreatesColimitsOfShape J (forget G C) where

instance [HasFiniteColimits C] : HasFiniteColimits (EquivariantObject G C) where
  out _ _ _ := inferInstance

instance [HasFiniteColimits C] : PreservesFiniteColimits (forget G C) where
  preservesFiniteColimits _ _ _ := inferInstance

end Colimits
end CatLib.EquivariantObject
