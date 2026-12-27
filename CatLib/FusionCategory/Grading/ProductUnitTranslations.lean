/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:59:57 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardUnitFrame
public import CatLib.TensorCategory.Extension.UnitTranslations

/-!
# Realizing translations by the marked objects

After passing to a coherent reassociation its scaling factors are one.
The original moves then act on the monoidal category of homogeneous
objects. Evaluating them at the unit realizes both actions by tensoring.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory Limits MonoidalCategory TensorReassociation Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} (a : P.CoherentReassociation)

abbrev marking : B ⥤ a.pieces := a.property.1.neutralFunctor a.identityCorrection
local notation "J" => marking a
local notation "U" => 𝟙_ a.pieces

theorem unit_eq : (λ_ (𝟙_ a.pieces)).hom =
    μ (J) (𝟙_ B) (𝟙_ B) ≫ (J).map (λ_ (𝟙_ B)).hom := by
  let C := ((P.presentation a.val).rescale a.identityCorrection.val).extensionData
    (a.property.1.neutralTensor a.identityCorrection)
  let j := a.identityCorrection.afterRescale
  let D := (P.homogeneousGrading a.val).rescaled a.identityCorrection.val
  exact congrArg Iso.hom ((D.rescale j.val).unitLeft_self (D.rescaled j.val).iso j.property
    C.unitMul C.cancelLeft C.cancelRight)

theorem marking_unit : ε (J) = 𝟙 (U) := by
  let : (tensorRight (𝟙_ a.pieces)).Faithful := Functor.Faithful.of_iso (rightUnitorNatIso _).symm
  apply (tensorRight (𝟙_ a.pieces)).map_injective
  apply (cancel_mono (λ_ (𝟙_ a.pieces)).hom).mp
  change ε (J) ▷ (U) ≫ _ = 𝟙 (U) ▷ (U) ≫ _
  rw [id_whiskerRight,Category.id_comp]
  conv_lhs => rw [a.unit_eq]
  exact (left_unitality (J) (𝟙_ B)).symm

theorem marking_left (Y : B) : μ (J) (𝟙_ B) Y ≫ (J).map (λ_ Y).hom = (λ_ ((J).obj Y)).hom := by
  have h := left_unitality (J) Y
  rw [a.marking_unit,id_whiskerRight,Category.id_comp] at h
  exact h.symm

theorem assoc_eq (X Y Z : a.pieces) :
    (ofMonoidal a.pieces).α X Y Z = (P.comparisons a.val).reassociation.α X Y Z := by
  let t := (P.comparisons a.val).reassociation.α X Y Z
  change (1 : kˣ) • (1 : kˣ) • t = t
  rw [one_smul,one_smul]

def unitMove (T : B) : (ofMonoidal a.pieces).BalancedMove where
  L := P.translateLeft T
  R := P.translateRight T
  l := P.leftMove T
  r := P.rightMove T
  b := P.balanceMove T
  l_first := P.leftMove_first a.val T
  l_second := P.leftMove_second a.val T
  b_first := P.balanceMove_first a.val T
  b_second := P.balanceMove_second a.val T
  left X Y Z := by
    simp only [a.assoc_eq]
    exact a.property.1.move_left T X Y Z
  right X Y Z := by
    simp only [a.assoc_eq]
    exact a.property.1.move_right T X Y Z
  balance₁ X Y Z := by
    simp only [a.assoc_eq]
    exact a.property.1.move_balance₁ T X Y Z
  balance₂ X Y Z := by
    simp only [a.assoc_eq]
    exact a.property.1.move_balance₂ T X Y Z

instance (T : B) (X Y : a.pieces) : IsIso ((a.unitMove T).l X Y) := by
  change IsIso (P.leftMove T X Y)
  unfold leftMove
  infer_instance

instance (T : B) (X Y : a.pieces) : IsIso ((a.unitMove T).b X Y) := by
  change IsIso (P.balanceMove T X Y)
  unfold balanceMove
  infer_instance

def unitMark (T : B) : (a.unitMove T).L.obj (U) ≅ (J).obj T := a.frame.v T

abbrev left (T : B) (X : a.pieces) :
    (show a.pieces from (P.translateLeft T).obj X) ≅ (J).obj T ⊗ X :=
  (a.unitMove T).leftIso (a.unitMark T) X

abbrev right (X : a.pieces) (T : B) :
    (show a.pieces from (P.translateRight T).obj X) ≅ X ⊗ (J).obj T :=
  (a.unitMove T).rightIso (a.unitMark T) X

theorem marking_tensor (T S : B) :
    P.leftMove T (U) ((J).obj S) ≫ (a.unitMark T).hom ▷ (J).obj S ≫ μ (J) T S =
      (P.translateLeft T).map (λ_ ((J).obj S)).hom ≫
        (P.translateLeft T).map (a.unitMark S).inv ≫
          P.leftActComp T S (U) ≫ (a.unitMark (T ⊗ S)).hom := by
  rw [← a.marking_left S]
  exact a.frame.tensor T S

end CatLib.PicardMultiplication.CoherentReassociation
