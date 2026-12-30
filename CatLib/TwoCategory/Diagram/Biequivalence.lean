/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:29:28 +08:00
-/
module

public import CatLib.TwoCategory.Diagram.Lift
public import CatLib.TwoCategory.Diagram.Transformation
public import CatLib.TwoCategory.EquivalenceLift

/-! # Postcomposition preserves biequivalences

A local equivalence is enough for equivalences of the transformation
categories. Essential surjectivity on objects is needed only to lift
arbitrary diagrams. All comparisons are pseudonatural and all morphisms
between them are modifications.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {A B J : Type*} [Bicategory A] [Bicategory B] [Bicategory J]
  (F : A ⥤ᵖ B)

section
variable [∀ a b, (F.mapFunctor a b).IsEquivalence] (T U : J ⥤ᵖ A)

/-- Pseudonatural transformations and modifications lift through any
pseudofunctor that is an equivalence on each hom category. -/
instance onHom_isEquivalence : (onHom F T U).IsEquivalence where
  faithful := (onHomFullyFaithful F T U).faithful
  full := (onHomFullyFaithful F T U).full
  essSurj := by
    constructor
    intro η
    let p (i : J) := (F.mapFunctor (T.obj i) (U.obj i)).objPreimage (η.app i)
    let e (i : J) : η.app i ≅ F.map (p i) :=
      ((F.mapFunctor (T.obj i) (U.obj i)).objObjPreimageIso (η.app i)).symm
    exact ⟨liftTransformation F η p e,⟨(liftTransformationIso F η p e).symm⟩⟩

instance post_mapFunctor_isEquivalence : ((post F J).mapFunctor T U).IsEquivalence :=
  inferInstanceAs (onHom F T U).IsEquivalence

/-- A specified equivalence of images lifts together with invertible
modifications on both pseudonatural transformations. -/
theorem exists_equivalence (e : Bicategory.Equivalence (T.comp F) (U.comp F)) :
    ∃ E : Bicategory.Equivalence T U,
      Nonempty ((onHom F T U).obj E.hom ≅ e.hom) ∧
      Nonempty ((onHom F U T).obj E.inv ≅ e.inv) :=
  exists_equivalence_of_map (post F J) (fun _ _ => inferInstance) (a := T) (b := U) e

/-- Local equivalences suffice to detect equivalence of arbitrary diagrams. -/
theorem equivalent_iff :
    Nonempty (Bicategory.Equivalence (T.comp F) (U.comp F)) ↔
    Nonempty (Bicategory.Equivalence T U) :=
  ⟨fun h => ⟨(exists_equivalence F T U h.some).choose⟩,
    fun h => ⟨mapEquivalence (post F J) h.some⟩⟩

end

variable (J)

/-- A biequivalence of targets induces a biequivalence of diagram
bicategories for every indexing bicategory. -/
instance post_isBiequivalence [h : IsBiequivalence F] : IsBiequivalence (post F J) where
  onHom T U := by
    let := h.onHom
    infer_instance
  onObjects T := by
    let := h.onHom
    choose p hp using fun j => h.onObjects (T.obj j)
    exact ⟨lift F T p (fun j => (hp j).some),lift_equivalence F T p (fun j => (hp j).some)⟩

end CatLib.TwoCategory.Diagram
