/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:24:57 +08:00
-/
module

public import CatLib.TensorCategory.Center.BrauerPicard
public import CatLib.TensorCategory.Center.PicardClasses

/-! # Recognizing the positive stabilizer by the right action -/

@[expose] public section
noncomputable section
namespace CatLib.PositiveAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open MonoidallyIsomorphic FusionCenter DualModuleCategory BraidedAutEquivClass
open Functor.LaxMonoidal
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false

section
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    [BraidedCategory A] [BraidedCategory B]

@[instance_reducible] def reverseBoth (F : A ⥤ B) [F.Braided] :
    letI := reverseBraiding A
    letI := reverseBraiding B
    F.Braided := by
  have w (X Y : A) : μ F X Y ≫ F.map (β_ Y X).inv =
      (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X := by
    apply (cancel_mono (F.map (β_ Y X).hom)).mp
    rw [Category.assoc,← F.map_comp,Iso.inv_hom_id,F.map_id,Category.comp_id,
      Category.assoc,Functor.LaxBraided.braided,Iso.inv_hom_id_assoc]
  letI := reverseBraiding A
  letI := reverseBraiding B
  exact { (inferInstance : F.Monoidal) with braided := w }

end

/-- Central translations are braided with the reversed braiding on the source. -/
@[instance_reducible] def centerActionReverseSource (k : Type*) [Field k]
    (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [∀ X : C, (actionLeft M X).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)] :
    letI := reverseBraiding (Center C)
    (DualModuleCategory.centerAction C M k).Braided := by
  letI := reverseBraiding (Center (DualModuleCategory C M k))
  letI : (DualModuleCategory.centerAction C M k).Braided := centerActionBraided k C M
  exact reverseBoth (DualModuleCategory.centerAction C M k)

/-- Inverting half-braidings is braided with the reversed braiding on the target. -/
@[instance_reducible] def centerOppositeReverseTarget (D : Type*) [Category* D]
    [MonoidalCategory D] :
    letI := reverseBraiding (Center Dᴹᵒᵖ)
    (CenterOpposite.functor D).Braided := by
  letI := reverseBraiding (Center D)
  letI := CenterOpposite.braided (C := D)
  exact reverseBoth (CenterOpposite.functor D)

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Positive central objects acting from the right, with reversed tensor order. -/
abbrev sectionRight (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :=
  (Center.ofBraided C ⋙ CenterOpposite.functor C) ⋙ Center.forget Cᴹᵒᵖ

instance sectionRight_equivalence : (sectionRight C).IsEquivalence :=
  inferInstanceAs (mopEquiv C).functor.IsEquivalence

theorem section_ext (F : C ⥤ Center C) [F.Braided]
    (h : MonoidallyIsomorphic (sectionRight C)
      ((F ⋙ CenterOpposite.functor C) ⋙ Center.forget Cᴹᵒᵖ)) :
    MonoidallyIsomorphic (Center.ofBraided C) F := by
  let L := Center.ofBraided C
  let R := CenterOpposite.functor C
  let a := reverseBoth L
  let b := reverseBoth F
  let c := CenterOpposite.braided (C := C)
  let := reverseBraiding C
  let := reverseBraiding (Center C)
  let : L.Braided := a
  let : F.Braided := b
  let : R.Braided := c
  apply MonoidallyIsomorphic.cancel R
  exact monoidallyIsomorphic_of_forget (L ⋙ R) (F ⋙ R)
    (fun Y => ⟨Y.unmop,𝟙 _,inferInstance⟩) h
end

variable {k : Type*} [Field k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C] [BraidedCategory C]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
local notation "P" => Center.ofBraided C
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ
local notation "J" => centerAction C M k
local notation "DC" => DualModuleCategory C M k
local notation "I" => positiveInduction k C M

variable (e : MoritaDualEquivalence (C := C) (D := C) k M)
local notation "R" => e.equiv.functor
local notation "T" => e.selected.equiv.functor
local notation "V" => Center.forget (DC)

theorem selected_square :
    MonoidallyIsomorphic (I) ((((P) ⋙ T) ⋙ O) ⋙ U ⋙ R) := by
  have a : MonoidallyIsomorphic ((J) ⋙ V) (((T) ⋙ O) ⋙ U ⋙ R) :=
    (e.selected_comparison.whiskerRight _).trans <| (assoc _ _ _).trans <|
      (induction_forget (R)).whiskerLeft _
  exact (a.whiskerLeft (P)).trans <| (assoc _ _ _).symm.trans <|
    ((assoc _ _ _).symm.whiskerRight _)

/-- The right action agrees with positive induction precisely when the
associated transport fixes the positive section monoidally. -/
theorem positive_iff :
    of e.selected ∈ trivialOn k (P) ↔
      MonoidallyIsomorphic (I) (sectionRight C ⋙ R) := by
  rw [mem_trivialOn]
  have a := (selected_square e).trans (assoc _ _ _).symm
  constructor
  · intro h
    exact a.trans (((h.whiskerRight _).whiskerRight _).whiskerRight _)
  · intro h
    exact (section_ext ((P) ⋙ T) (MonoidallyIsomorphic.cancel (R) (h.symm.trans a))).symm


/-- Equip a module with the right action given by positive induction. -/
def dual (a : (positiveInduction k C M).IsEquivalence) :
    MoritaDualEquivalence (C := C) (D := C) k M := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  exact {
    equiv := E.symm.trans (I).asEquivalence
    monoidal := (inferInstance : (E.inverse ⋙ I).Monoidal)
    linear r f g m := by
      change (actionRight C m).map (r • f + g) = r • (actionRight C m).map f + (actionRight C m).map g
      rw [Functor.map_add,Functor.map_smul] }

theorem dual_positive (a : (positiveInduction k C M).IsEquivalence) :
    MonoidallyIsomorphic (I) (sectionRight C ⋙ (dual a).equiv.functor) := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  have l : MonoidallyIsomorphic (𝟭 _ ⋙ I) (I) :=
    ⟨(I).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (I).leftUnitor.hom)⟩
  exact l.symm.trans (((unit E).whiskerRight (I)).trans (assoc E.functor E.inverse (I)))

theorem dual_fixes (a : (positiveInduction k C M).IsEquivalence) :
    of (dual a).selected ∈ trivialOn k (P) :=
  (positive_iff _).mpr (dual_positive a)

theorem positive_invertible (h : of e.selected ∈ trivialOn k (P)) :
    (I).IsEquivalence := by
  obtain ⟨i,_⟩ := (positive_iff e).mp h
  exact Functor.isEquivalence_of_iso i.symm

end CatLib.PositiveAction
