/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:30:47 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceQuotient
public import CatLib.CategoryTheory.Monoidal.Quotient
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Restricting cyclic traces to full subcategories

The trace radical is computed by pairing with every return morphism.
Fullness leaves this test unchanged, so the quotient of the subcategory
embeds fully faithfully in the ambient quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V) (P : ObjectProperty C)

/-- Restrict the trace to the full subcategory on `P`, by `f ↦ tr (ι.map f)`. -/
def restrict : CyclicTrace k P.FullSubcategory V where
  tr X := (t.tr X.obj).comp (P.ι.mapLinearMap k)
  cyclic f g := t.cyclic f.hom g.hom

/-- Fullness makes the two closure tests equivalent, as every return
arrow in the ambient category lifts to the full subcategory. -/
theorem restrict_relation_iff {X Y : P.FullSubcategory} (f g : X ⟶ Y) :
    (t.restrict P).relation f g ↔ t.relation f.hom g.hom :=
  ⟨fun h a => h (ObjectProperty.homMk a), fun h a => h a.hom⟩

/-- The inclusion of the quotients sends `[f]` to `[ι.map f]`. -/
def quotientInclusion : (t.restrict P).Quot ⥤ t.Quot :=
  CategoryTheory.Quotient.lift _ (P.ι ⋙ t.project) fun _ _ f g h =>
    CategoryTheory.Quotient.sound _ ((t.restrict_relation_iff P f g).mp h)

instance : (t.quotientInclusion P).Additive where
  map_add := by rintro _ _ ⟨f⟩ ⟨g⟩; rfl

instance : (t.quotientInclusion P).Linear k where
  map_smul := by rintro _ _ ⟨f⟩ _; rfl

instance : (t.quotientInclusion P).Full where
  map_surjective := by
    rintro X Y ⟨f⟩
    exact ⟨(t.restrict P).project.map (X := X.as) (Y := Y.as) (ObjectProperty.homMk f), rfl⟩

instance : (t.quotientInclusion P).Faithful where
  map_injective := by
    rintro X Y ⟨f⟩ ⟨g⟩ h
    exact CategoryTheory.Quotient.sound _ ((t.restrict_relation_iff P f g).mpr
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp h))

instance [MonoidalCategory C] [P.IsMonoidal] [TensorStable t.relation] :
    TensorStable (t.restrict P).relation where
  left X _ _ {f g} h := (t.restrict_relation_iff P _ _).mpr
    (TensorStable.left X.obj ((t.restrict_relation_iff P f g).mp h))
  right _ _ {f g} X h := (t.restrict_relation_iff P _ _).mpr
    (TensorStable.right X.obj ((t.restrict_relation_iff P f g).mp h))

end CatLib.CyclicTrace
