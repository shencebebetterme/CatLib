/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:40:11 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.TensoratorGauge
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Tensorators cut out by associativity and braiding

An underlying functor sending the unit to an isomorphic object can be
tested for strong monoidality by an invertible two-cochain satisfying
the quadratic associativity equation. Compatibility with the braiding
is an additional linear equation on that same cochain.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (k : Type*) [Field k] [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  (F : C ⥤ D)

/-- The reverse implication uses only a witness that the unit has the
correct image. The comparison compatible with the tensorator is recovered. -/
theorem tensorator_iff (unit : Nonempty (𝟙_ D ≅ F.obj (𝟙_ C))) (t : TwoCochain F) :
    (∃ m : F.Monoidal, tensorator F m = t) ↔
      IsIso t ∧ associativityForm F k t t = 0 := by
  constructor
  · rintro ⟨m,rfl⟩
    refine ⟨?_,tensorator_quadratic F k m⟩
    let := m
    exact inferInstanceAs (IsIso (Functor.curriedTensorPreIsoPost F).hom)
  · rintro ⟨h,a⟩
    let μ (X Y : C) := ((asIso t).app X).app Y
    have assoc (X Y Z : C) :
        (μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
          (α_ _ _ _).hom ≫ F.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom := by
      apply Eq.symm
      apply sub_eq_zero.mp
      exact NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app a X) Y) Z
    exact ⟨(coreMonoidalOfAssociativity F unit.some μ t.natural assoc).toMonoidal,rfl⟩

variable [BraidedCategory C] [BraidedCategory D]

/-- Failure to intertwine the two braidings, linear in the tensorator. -/
def crossingForm : TwoCochain F →ₗ[k]
    (curriedTensorPre F ⟶ (curriedTensorPost F).flip) where
  toFun t := (t ≫ (Functor.postcompose₂.obj F).map (BraidedCategory.curriedBraidingNatIso C).hom :
      curriedTensorPre F ⟶ (curriedTensorPost F).flip) -
    ((((Functor.whiskeringLeft₂ _).obj F).obj F).map
      (BraidedCategory.curriedBraidingNatIso D).hom ≫ (flipFunctor _ _ _).map t :
      curriedTensorPre F ⟶ (curriedTensorPost F).flip)
  map_add' a b := by
    ext X Y
    simp
    abel
  map_smul' c a := by
    ext X Y
    simp [smul_sub]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem crossingForm_app (t : TwoCochain F) (X Y : C) :
    ((crossingForm k F t).app X).app Y = t.atPair X Y ≫ F.map (β_ X Y).hom -
      (β_ (F.obj X) (F.obj Y)).hom ≫ t.atPair Y X := rfl

/-- Equations on a natural transformation, with no coherence data as input. -/
def IsBraidedTensorator (t : TwoCochain F) : Prop :=
  IsIso t ∧ associativityForm F k t t = 0 ∧ crossingForm k F t = 0

theorem braidedTensorator_iff (unit : Nonempty (𝟙_ D ≅ F.obj (𝟙_ C))) (t : TwoCochain F) :
    (∃ m : F.Braided, tensorator F m.toMonoidal = t) ↔ IsBraidedTensorator k F t := by
  rw [IsBraidedTensorator,← and_assoc,← tensorator_iff k F unit]
  constructor
  · rintro ⟨m,rfl⟩
    refine ⟨⟨m.toMonoidal,rfl⟩,?_⟩
    let := m
    ext X Y
    exact sub_eq_zero.mpr (Functor.Braided.braided (F := F) X Y)
  · rintro ⟨⟨m,rfl⟩,e⟩
    let := m
    have b (X Y : C) : μ F X Y ≫ F.map (β_ X Y).hom =
        (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X :=
      sub_eq_zero.mp (NatTrans.congr_app (NatTrans.congr_app e X) Y)
    exact ⟨{ braided := b },rfl⟩

end CatLib.DavydovYetter
