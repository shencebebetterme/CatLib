/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.RibbonTrace
public import Mathlib.CategoryTheory.Quotient

/-! # Negligible morphisms and the trace quotient (BK §3.3) -/

@[expose] public section
namespace CatLib

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasZeroMorphisms C]

/-- A morphism `f : X ⟶ Y` is negligible for the ribbon structure `r` when every
way of closing it with a morphism `g : Y ⟶ X` has zero trace. -/
def NegligibleMorphism (r : RibbonStructure C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, (r.trace (f ≫ g)).asHom = 0

/-- A ribbon object `X` is negligible for `r` when every endomorphism has zero trace. -/
def NegligibleObject (r : RibbonStructure C) (X : C) : Prop :=
  ∀ f : X ⟶ X, (r.trace f).asHom = 0

/-- Testing the identity tests every endomorphism of `X`, so negligibility of `X`
is exactly negligibility of its identity morphism for `r`. -/
theorem negligibleObject_iff_id (r : RibbonStructure C) (X : C) :
    NegligibleObject r X ↔ NegligibleMorphism r (𝟙 X) := by
  simp [NegligibleObject, NegligibleMorphism]

/-- If `f` is negligible for `r`, composing on its right with any `g` remains negligible. -/
theorem NegligibleMorphism.comp {r : RibbonStructure C} {X Y Z : C} {f : X ⟶ Y}
    (hf : NegligibleMorphism r f) (g : Y ⟶ Z) : NegligibleMorphism r (f ≫ g) := by
  intro h
  simpa only [Category.assoc] using hf (g ≫ h)

/-- Composing any `f` with a negligible `g` is negligible, by cyclicity of the trace. -/
theorem NegligibleMorphism.precomp {r : RibbonStructure C} {X Y Z : C} {g : Y ⟶ Z}
    (hg : NegligibleMorphism r g) (f : X ⟶ Y) : NegligibleMorphism r (f ≫ g) := by
  intro h
  rw [Category.assoc, r.trace_cyclic f (g ≫ h), Category.assoc]
  exact hg (h ≫ f)

/-- Two parallel arrows of a ribbon category give the same trace against every
return arrow precisely when the trace pairing cannot distinguish them. -/
def traceRelation (r : RibbonStructure C) : HomRel C :=
  fun {_ _} f g => ∀ h, r.trace (f ≫ h) = r.trace (g ≫ h)

/-- Cyclicity of the trace makes `traceRelation r` a category congruence. -/
instance traceRelationCongruence (r : RibbonStructure C) : Congruence (traceRelation r) where
  equivalence := {
    refl := fun _ _ => rfl
    symm := fun h t => (h t).symm
    trans := fun h h' t => (h t).trans (h' t) }
  comp_right f h t := by simpa only [Category.assoc] using h (f ≫ t)
  comp_left := by
    intro X Y Z f g g' h t
    simp only [Category.assoc]
    rw [r.trace_cyclic f (g ≫ t), r.trace_cyclic f (g' ≫ t)]
    simpa only [Category.assoc] using h (t ≫ f)

/-- In a linear ribbon category, the quotient identifies `f` and `g` exactly
when their difference is negligible. Applied to tilting modules, this is the
morphism quotient of Definition 3.3.19. -/
theorem quotient_eq_iff_negligible (k : Type*) [Field k] {D : Type*} [Category* D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [RigidCategory D] [BraidedCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] (r : RibbonStructure D)
    {X Y : D} (f g : X ⟶ Y) :
    (CategoryTheory.Quotient.functor (traceRelation r)).map f =
      (CategoryTheory.Quotient.functor (traceRelation r)).map g ↔ NegligibleMorphism r (f - g) := by
  rw [CategoryTheory.Quotient.functor_map_eq_iff]
  change (∀ h, r.trace (f ≫ h) = r.trace (g ≫ h)) ↔ _
  constructor
  · intro heq h
    change r.traceLinear k X ((f - g) ≫ h) = 0
    rw [Preadditive.sub_comp, map_sub, sub_eq_zero]
    exact congrArg End.asHom (heq h)
  · intro hn h
    apply End.ext
    have hz := hn h
    change r.traceLinear k X ((f - g) ≫ h) = 0 at hz
    rwa [Preadditive.sub_comp, map_sub, sub_eq_zero] at hz

end CatLib
