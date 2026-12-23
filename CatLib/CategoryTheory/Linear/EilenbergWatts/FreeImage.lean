/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:53:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.FreeComparison
public import CatLib.CategoryTheory.Linear.EilenbergWatts.MixedEvaluation
public import CatLib.TensorCategory.Module.FreeTransport

/-! # The free image of a restriction functor and its two linear embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts.FreeComparison
open CategoryTheory Category MonoidalCategory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {D : Type*} [Category* D] {L : ModuleCat.{u} A ⥤ D} {R : D ⥤ ModuleCat.{u} A}
    (a : L ⊣ R) (h : continuousRightExact k A (L ⋙ R))

variable (k R) in
abbrev Image := InducedCategory (D ⥤ ModuleCat.{u} A) (fun X : RightExactEnd k A => R ⋙ X.obj)

local notation "T" => @rightModuleMonad _ _ _ (composite h) (mon a h)

def comparison : Image k R ⥤ (T).Algebra where
  obj X := (T).free.obj X
  map {X Y} f := lift a h (X:=X) (Y:=Y) f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def fullyFaithful : (comparison a h).FullyFaithful where
  preimage {X Y} f := InducedCategory.homMk (lower a h (X:=X) (Y:=Y) f)
  map_preimage {X Y} f := lift_lower a h (X:=X) (Y:=Y) f
  preimage_map {X Y} f := InducedCategory.hom_ext (lower_lift a h (X:=X) (Y:=Y) f.hom)

instance : (comparison a h).Additive where map_add := rfl
instance : (comparison a h).Linear k where map_smul _ _ := rfl

section
variable (k) (U : ModuleCat.{u} B ⥤ ModuleCat.{u} A)
    [U.Additive] [U.Linear k] [PreservesColimits U]

def toArrows : Image k U ⥤ Mixed.Arrows k A B where
  obj X := by
    let Y : RightExactEnd k A := X
    have := rightExactEnd_additive k A Y
    have : Y.obj.Linear k := Y.property.1.2
    have := rightExactEnd_preserves k A Y
    exact ⟨U ⋙ Y.obj,⟨inferInstanceAs (U ⋙ Y.obj).Additive,
      inferInstanceAs ((U ⋙ Y.obj).Linear k)⟩,inferInstanceAs (PreservesColimits (U ⋙ Y.obj))⟩
  map f := ObjectProperty.homMk f.hom

def toArrowsFullyFaithful : (toArrows k U).FullyFaithful where
  preimage f := InducedCategory.homMk f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (toArrows k U).Additive where map_add := rfl
instance : (toArrows k U).Linear k where map_smul _ _ := rfl

/-- The mixed coefficient of X is X(U(B)), with the right B-action
induced by right multiplication on the regular module. -/
def coefficient : Image k U ⥤ Mixed k A B := toArrows k U ⋙ Mixed.evaluation k A B

def coefficientFullyFaithful : (coefficient k U).FullyFaithful :=
  (toArrowsFullyFaithful k U).comp (Mixed.evaluationFullyFaithful k A B)

instance : (coefficient k U).Additive := by unfold coefficient; infer_instance
instance : (coefficient k U).Linear k := by unfold coefficient; infer_instance

end

end CatLib.ModuleEilenbergWatts.FreeComparison
