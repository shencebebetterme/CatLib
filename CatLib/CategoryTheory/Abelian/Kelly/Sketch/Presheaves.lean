/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:21:39 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Filtered
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Presentable.Finite


/-! # Linear presheaves and their pointwise colimits

Here the domain is an arbitrary small preadditive k-linear category,
including the linear tensor product before adjoining finite colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable (X)

def additiveLinear : ObjectProperty (Xᵒᵖ ⥤ ModuleCat.{u} k) :=
  fun H => H.Additive ∧ H.Linear k

abbrev Psh := (additiveLinear k X).FullSubcategory

variable {k X}

instance (H : Psh k X) : H.obj.Additive := H.property.1
instance (H : Psh k X) : H.obj.Linear k := H.property.2

section Colimit

variable {K : Type u} [SmallCategory K]

omit [Linear k X] in
theorem colimit_additive (G : K ⥤ Xᵒᵖ ⥤ ModuleCat.{u} k)
    (h : ∀ j, (G.obj j).Additive) : (colimit G).Additive where
  map_add {A B} {f g} := by
    apply (isColimitOfPreserves ((evaluation _ _).obj A) (colimit.isColimit G)).hom_ext
    intro j
    change (colimit.ι G j).app A ≫ (colimit G).map (f + g) =
      (colimit.ι G j).app A ≫ ((colimit G).map f + (colimit G).map g)
    rw [← (colimit.ι G j).naturality, (G.obj j).map_add, Preadditive.add_comp,
      Preadditive.comp_add, (colimit.ι G j).naturality, (colimit.ι G j).naturality]

instance : (additiveLinear k X).IsClosedUnderColimitsOfShape K where
  colimitsOfShape_le H := by
    rintro ⟨p⟩
    have := colimit_additive p.diag (fun j => (p.prop_diag_obj j).1)
    have := colimit_linear p.diag (fun j => (p.prop_diag_obj j).2)
    let e : colimit p.diag ≅ H := (colimit.isColimit p.diag).coconePointUniqueUpToIso p.isColimit
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e⟩

end Colimit

instance : HasColimits (Psh k X) := ⟨fun _ _ => inferInstance⟩

instance : PreservesColimits (additiveLinear k X).ι := ⟨@fun _ _ => inferInstance⟩

variable (k X)

/-- Linear Yoneda, landing in additive linear presheaves. -/
def y : X ⥤ Psh k X :=
  (additiveLinear k X).lift (linearYoneda k X) (fun _ => ⟨inferInstance,inferInstance⟩)

instance : (y k X).Additive where
  map_add {A B} {f g} := by
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun Z => ModuleCat.hom_ext (LinearMap.ext fun h => ?_))
    exact Preadditive.comp_add _ _ _ h f g

instance : (y k X).Linear k where
  map_smul {A B} f a := by
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun Z => ModuleCat.hom_ext (LinearMap.ext fun h => ?_))
    exact Linear.comp_smul _ _ _ h a f

instance : (y k X).Full :=
  have : (y k X ⋙ (additiveLinear k X).ι).Full := inferInstanceAs (linearYoneda k X).Full
  Functor.Full.of_comp_faithful _ (additiveLinear k X).ι

instance : (y k X).Faithful :=
  have : (y k X ⋙ (additiveLinear k X).ι).Faithful := inferInstanceAs (linearYoneda k X).Faithful
  Functor.Faithful.of_comp _ (additiveLinear k X).ι

end CatLib.Kelly.Sketch
