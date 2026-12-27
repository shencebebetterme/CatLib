/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNeutralCrossing
public import CatLib.FusionCategory.Grading.PicardRealization
public import CatLib.FusionCategory.Grading.PicardMoves
public import CatLib.FusionCategory.Grading.PicardReassociationScale
public import CatLib.TensorCategory.Extension.BalancedTranslation

/-! # Central translations on the corrected homogeneous category

The lineators of the balanced products continue to satisfy all four
compatibilities with a corrected associator. A neutral charge now gives a
bimodule endofunctor on the entire homogeneous category.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory OrthogonalSum TensorReassociation
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {P : PicardMultiplication k G C} {a : P.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction)
    (b : P.NeutralCharge) (T : C)

/-- The positive comparison is a natural isomorphism of endofunctors. -/
def NeutralCharge.interchange : P.translateLeft T ≅ P.translateRight T :=
  NatIso.ofComponents (fun X => (P.tag X.degree).mapIso (b.iso X.degree T X.obj)) (by
    intro X Y f
    induction f using OrthogonalSum.hom_induction with
    | zero X Y => simp
    | @single g x y f =>
      have e := congrArg (P.tag g).map (b.natural g T f)
      rw [Functor.map_comp,Functor.map_comp] at e
      exact e)

variable [IsAlgClosed k]

namespace CompatibleReassociation
/-- The monoidal category of homogeneous objects, before the sum completion. -/
abbrev corrected :=
  (((P.presentation a).rescale j.val).extensionData (h.neutralTensor j)).Corrected j.afterRescale

local notation "K" => corrected h j

theorem corrected_assoc (X Y Z : K) :
    (P.comparisons (P.scale a j.val)).reassociation.α X Y Z = (α_ X Y Z).hom := by
  refine (P.scale_α a j.val X Y Z).trans ?_
  change _ = 1 • ((P.homogeneousGrading a).rescale j.val).α X Y Z
  rw [one_smul]

/-- All four balanced squares survive the chosen cochain correction. -/
def correctedMove : (ofMonoidal (K)).BalancedMove where
  L := P.translateLeft T
  R := P.translateRight T
  l := P.leftMove T
  b := P.balanceMove T
  r := P.rightMove T
  l_first := P.leftMove_first a T
  l_second := P.leftMove_second a T
  b_first := P.balanceMove_first a T
  b_second := P.balanceMove_second a T
  left X Y Z := by
    have e := (h.scale j.val).move_left T X Y Z
    rw [h.corrected_assoc j,h.corrected_assoc j] at e
    exact e
  right X Y Z := by
    have e := (h.scale j.val).move_right T X Y Z
    rw [h.corrected_assoc j,h.corrected_assoc j] at e
    exact e
  balance₁ X Y Z := by
    have e := (h.scale j.val).move_balance₁ T X Y Z
    rw [h.corrected_assoc j,h.corrected_assoc j] at e
    exact e
  balance₂ X Y Z := by
    have e := (h.scale j.val).move_balance₂ T X Y Z
    rw [h.corrected_assoc j,h.corrected_assoc j] at e
    exact e

instance leftMove_iso (X Y : K) : IsIso ((h.correctedMove j T).l X Y) :=
  inferInstanceAs (IsIso ((P.tag _).map ((P.product X.degree Y.degree).outer.leftIso T X.obj Y.obj).hom))

instance balanceMove_iso (X Y : K) : IsIso ((h.correctedMove j T).b X Y) :=
  inferInstanceAs (IsIso ((P.tag _).map ((P.product X.degree Y.degree).tensor.obj.balance X.obj T Y.obj).hom))

def swap : (h.correctedMove j T).L ≅ (h.correctedMove j T).R :=
  b.interchange T

theorem swap_contracts :
    (h.correctedMove j T).Contracts (h.swap j b T) := by
  rintro ⟨g,x⟩ ⟨l,y⟩
  let V := P.product g l
  have e := congrArg (P.tag (g*l)).map
    ((Iso.eq_comp_inv (V.outer.rightIso x y T)).mpr (b.pair g l T x y))
  simp only [BalancedBifunctor.contract_eq,Functor.map_comp,Category.assoc] at e
  rw [← P.tag_right a (b.iso g T x).hom y,← P.tag_left a x (b.iso l T y).hom] at e
  simp only [TensorReassociation.BalancedMove.middle, Category.assoc]
  exact e

/-- The central action on the corrected homogeneous category. -/
def centralTranslation : BimoduleFunctor (K) (K) (K) (K) :=
  ((h.correctedMove j T).colineators (h.swap j b T) (h.swap_contracts j b T)).bimodule

end CompatibleReassociation
end CatLib.PicardMultiplication
