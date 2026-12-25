/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:37:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Slices
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Recover
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor


/-! # Representing a bilinear right exact functor on the finite colimit closure
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (C D : Type u) [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasFiniteColimits C] [HasFiniteColimits D]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

variable {k C D}

theorem additive {P : Type w} [Category.{u} P] [Preadditive P] [HasFiniteColimits P]
    (F : P ⥤ E) (h : PreservesFiniteColimits F) : F.Additive := by
  have : HasZeroObject P := hasZeroObject_of_hasInitial_object
  have : HasZeroObject E := hasZeroObject_of_hasInitial_object
  have : HasBinaryBiproducts P := HasBinaryBiproducts.of_hasBinaryCoproducts
  exact rightExactFunctor_le_additiveFunctor P E F (by rw [rightExactFunctor_iff]; exact h)

omit [HasFiniteColimits C] [HasFiniteColimits D] [HasFiniteColimits E] in
theorem of_iso {T U : C × D ⥤ E} (e : T ≅ U) (h : bilinear k C D E T) :
    bilinear k C D E U :=
  ⟨fun Y => ofIso (Functor.isoWhiskerLeft _ e) (h.1 Y),
   fun X => ofIso (Functor.isoWhiskerLeft _ e) (h.2 X)⟩

variable (T : Birex k C D E)
local instance (Y : D) : (Prod.sectL C Y ⋙ T.obj).Linear k := (T.property.1 Y).2
local instance (X : C) : (Prod.sectR X D ⋙ T.obj).Linear k := (T.property.2 X).2
local instance (Y : D) : (Prod.sectL C Y ⋙ T.obj).Additive := additive _ (T.property.1 Y).1
local instance (X : C) : (Prod.sectR X D ⋙ T.obj).Additive := additive _ (T.property.2 X).1

theorem respects_lift : Respects (relations k C D) (lift k T.obj) :=
  (respects_iff k _).mpr (of_iso (exteriorLiftIso k T.obj).symm T.property)

def extension : Rex k (Product k C D) E :=
  ⟨extend k (lift k T.obj) (respects_lift T),inferInstance,inferInstance⟩

def restriction : (precompose (pairs k C D) E).obj (extension T) ≅ T :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (exterior k C D)
    (recover k (lift k T.obj) (respects_lift T)) ≪≫ exteriorLiftIso k T.obj)

end CatLib.Kelly.Pairs
