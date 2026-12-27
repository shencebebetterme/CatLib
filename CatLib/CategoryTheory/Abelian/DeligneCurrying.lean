/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:36:35 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne
public import CatLib.TensorCategory.DeligneTensor

/-! # Currying the universal property of the Deligne product

On abelian categories, the curried universal property and the one formulated
on pairs give the same Deligne product, including its specified exterior functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Functor
universe v u
variable (k : Type*) [Field k]
  {C D P : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} P]
  [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]

section
variable (L : Type u) [Category.{v} L] [Abelian L] [Linear k L]

private def linearComparison :
    RightExactLinearFunctor k P L ⥤ (TensorCategory.rightExactLinear k P L).FullSubcategory :=
  (TensorCategory.rightExactLinear k P L).lift (rightExactLinear k P L).ι
    fun F => (rightExactLinear_iff k).mp F.property

private instance : (linearComparison (P := P) k L).IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
  full := Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
  essSurj := ⟨fun F => ⟨⟨F.obj, (rightExactLinear_iff k).mpr F.property⟩,
    ⟨ObjectProperty.isoMk _ (Iso.refl _)⟩⟩⟩

/-- Curry a separately right exact linear bifunctor. -/
def curryBilinear : RightExactBilinearFunctor k C D L ⥤
    (TensorCategory.rightExactBilinear k C D L).FullSubcategory :=
  (TensorCategory.rightExactBilinear k C D L).lift ((rightExactBilinear k C D L).ι ⋙ curry)
    fun F => (rightExactBilinear_iff k L).mp F.property

instance : (curryBilinear (C := C) (D := D) k L).IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
  full := Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
  essSurj := ⟨fun F => by
    refine ⟨⟨uncurry.obj F.obj, (rightExactBilinear_iff k L).mpr ?_⟩,
      ⟨ObjectProperty.isoMk _ (currying.unitIso.app F.obj).symm⟩⟩
    rw [curry_obj_uncurry_obj]
    exact F.property⟩

private theorem curry_universal_iff (T : RightExactBilinearFunctor k C D P) :
    (deligneRestriction k L T).IsEquivalence ↔
      (TensorCategory.postcompBilinear k L (curry.obj T.obj)
        ((rightExactBilinear_iff k P).mp T.property)).IsEquivalence := by
  let R := deligneRestriction k L T
  let S := TensorCategory.postcompBilinear k L (curry.obj T.obj)
    ((rightExactBilinear_iff k P).mp T.property)
  let I := linearComparison (P := P) k L
  let J := curryBilinear (C := C) (D := D) k L
  let e : R ⋙ J ≅ I ⋙ S :=
    NatIso.ofComponents (fun _ => ObjectProperty.isoMk _ (Iso.refl _)) fun {F G} a => by
      apply ObjectProperty.hom_ext
      ext X Y
      change a.hom.app (T.obj.obj (X,Y)) ≫ 𝟙 _ = 𝟙 _ ≫ a.hom.app (T.obj.obj (X,Y))
      rw [Category.comp_id, Category.id_comp]
  constructor
  · intro h
    have := Functor.isEquivalence_of_iso e
    exact Functor.isEquivalence_of_comp_left I S
  · intro h
    have := Functor.isEquivalence_of_iso e.symm
    exact Functor.isEquivalence_of_comp_right R J

end

variable {k}

/-- The curried form of the Deligne universal property. -/
theorem DeligneTensorProduct.isDeligneTensorProduct (S : DeligneTensorProduct.{v,u} k C D P) :
    TensorCategory.IsDeligneTensorProduct k (curry.obj S.tensor.obj) where
  isRightExactBilinear := (rightExactBilinear_iff k P).mp S.tensor.property
  abelian := ⟨inferInstance, rfl⟩
  isEquivalence L _ _ _ := (curry_universal_iff k L S.tensor).mp (S.universal L)

/-- Regard a curried exterior tensor product as a Deligne product on pairs. -/
def TensorCategory.IsDeligneTensorProduct.uncurryProduct {T : C ⥤ D ⥤ P}
    (h : TensorCategory.IsDeligneTensorProduct k T) : DeligneTensorProduct.{v,u} k C D P where
  tensor := ⟨uncurry.obj T, (rightExactBilinear_iff k P).mpr (by
    rw [curry_obj_uncurry_obj]
    exact h.isRightExactBilinear)⟩
  universal L _ _ _ := by
    apply (curry_universal_iff k L _).mpr
    have h' : IsDeligneTensorProduct k (curry.obj (uncurry.obj T)) := by
      rw [curry_obj_uncurry_obj]
      exact h
    exact h'.isEquivalence L

end CatLib
