/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:29:18 +08:00
-/
module

public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! # Limits and colimits in a dependent product

The family index, the shape and the morphisms may live in unrelated
universes. Evaluation both preserves and jointly detects the universal
properties. The same argument applies to the empty product.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Pi
open Limits
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} {M : I → Type*} [∀ i, Category (M i)] [Category* J]

/-- The projections jointly detect limit cones. -/
def isLimit {F : J ⥤ ∀ i, M i} {c : Cone F}
    (p : ∀ i, IsLimit ((eval M i).mapCone c)) : IsLimit c where
  lift s i := (p i).lift ((eval M i).mapCone s)
  fac s j := funext fun i => (p i).fac ((eval M i).mapCone s) j
  uniq s m h := funext fun i =>
    (p i).uniq ((eval M i).mapCone s) (m i) fun j => congrFun (h j) i

/-- The projections jointly detect colimit cocones. -/
def isColimit {F : J ⥤ ∀ i, M i} {c : Cocone F}
    (p : ∀ i, IsColimit ((eval M i).mapCocone c)) : IsColimit c where
  desc s i := (p i).desc ((eval M i).mapCocone s)
  fac s j := funext fun i => (p i).fac ((eval M i).mapCocone s) j
  uniq s m h := funext fun i =>
    (p i).uniq ((eval M i).mapCocone s) (m i) fun j => congrFun (h j) i

/-- The cone with the chosen limits as coordinates. -/
def limitCone (F : J ⥤ ∀ i, M i) [∀ i, HasLimit (F ⋙ eval M i)] : LimitCone F where
  cone := {
    pt i := limit (F ⋙ eval M i)
    π := {
      app j i := limit.π (F ⋙ eval M i) j
      naturality _ _ f := funext fun i =>
        (Category.id_comp _).trans (limit.w (F ⋙ eval M i) f).symm } }
  isLimit := isLimit fun i => limit.isLimit (F ⋙ eval M i)

/-- The cocone with the chosen colimits as coordinates. -/
def colimitCocone (F : J ⥤ ∀ i, M i) [∀ i, HasColimit (F ⋙ eval M i)] :
    ColimitCocone F where
  cocone := {
    pt i := colimit (F ⋙ eval M i)
    ι := {
      app j i := colimit.ι (F ⋙ eval M i) j
      naturality _ _ f := funext fun i =>
        (colimit.w (F ⋙ eval M i) f).trans (Category.comp_id _).symm } }
  isColimit := isColimit fun i => colimit.isColimit (F ⋙ eval M i)

instance hasLimitsOfShape [∀ i, HasLimitsOfShape J (M i)] :
    HasLimitsOfShape J (∀ i, M i) where
  has_limit F := HasLimit.mk (limitCone F)

instance hasColimitsOfShape [∀ i, HasColimitsOfShape J (M i)] :
    HasColimitsOfShape J (∀ i, M i) where
  has_colimit F := HasColimit.mk (colimitCocone F)

instance eval_preservesLimitsOfShape [∀ i, HasLimitsOfShape J (M i)] (i : I) :
    PreservesLimitsOfShape J (eval M i) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone (limitCone F).isLimit (limit.isLimit (F ⋙ eval M i))

instance eval_preservesColimitsOfShape [∀ i, HasColimitsOfShape J (M i)] (i : I) :
    PreservesColimitsOfShape J (eval M i) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (colimitCocone F).isColimit (colimit.isColimit (F ⋙ eval M i))

variable {D : Type*} [Category* D] (F : ∀ i, D ⥤ M i)

instance preservesLimitsOfShape_pi' [∀ i, PreservesLimitsOfShape J (F i)] :
    PreservesLimitsOfShape J (Functor.pi' F) where
  preservesLimit := ⟨fun {c} h =>
    ⟨isLimit (c := (Functor.pi' F).mapCone c) fun i => isLimitOfPreserves (F i) h⟩⟩

instance preservesColimitsOfShape_pi' [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (Functor.pi' F) where
  preservesColimit := ⟨fun {c} h =>
    ⟨isColimit (c := (Functor.pi' F).mapCocone c) fun i => isColimitOfPreserves (F i) h⟩⟩

instance preservesFiniteLimits_pi' [∀ i, PreservesFiniteLimits (F i)] :
    PreservesFiniteLimits (Functor.pi' F) := ⟨fun _ _ _ => inferInstance⟩

instance preservesFiniteColimits_pi' [∀ i, PreservesFiniteColimits (F i)] :
    PreservesFiniteColimits (Functor.pi' F) := ⟨fun _ _ _ => inferInstance⟩

end CategoryTheory.Pi
