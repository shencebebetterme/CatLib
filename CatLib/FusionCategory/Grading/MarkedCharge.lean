/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:07:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedChargeLaws

/-!
# Positive charges and central markings

Transport between the two module actions and the two tensorings by the
marked object identifies exactly the positive charges and braided central
lifts. This comparison is made before taking any quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite RelativeHalfBraiding TensorReassociation
open Functor.LaxMonoidal Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u

namespace TensorReassociation.BalancedMove
variable {H : Type*} [Category* H] [MonoidalCategory H]
    (d : (ofMonoidal H).BalancedMove)
    [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (d.b X Y)]
    {J : H} (v : d.L.obj (𝟙_ H) ≅ J) (b : HalfBraiding J)

theorem contract_of_half (x y : H) (f : d.L.obj x ⟶ d.R.obj x)
    (g : d.L.obj y ⟶ d.R.obj y) (w : d.L.obj (x ⊗ y) ⟶ d.R.obj (x ⊗ y))
    (hf : (d.leftIso v x).inv ≫ f = (b.β x).hom ≫ (d.rightIso v x).inv)
    (hg : (d.leftIso v y).inv ≫ g = (b.β y).hom ≫ (d.rightIso v y).inv)
    (hw : (d.leftIso v (x ⊗ y)).inv ≫ w = (b.β (x ⊗ y)).hom ≫ (d.rightIso v (x ⊗ y)).inv) :
    w = d.l x y ≫ f ▷ y ≫ d.b x y ≫ x ◁ g ≫ d.r x y := by
  rw [Iso.eq_comp_inv] at hf hg hw
  apply (cancel_mono (d.rightIso v (x ⊗ y)).hom).mp
  apply (cancel_mono (α_ x y J).hom).mp
  apply (cancel_epi (d.leftIso v (x ⊗ y)).inv).mp
  simp only [Category.assoc,d.rightIso_tensor]
  rw [← Category.assoc w,← Category.assoc,← Category.assoc,hw,b.monoidal]
  apply (cancel_epi (d.leftIso v (x ⊗ y)).hom).mp
  rw [Iso.hom_inv_id_assoc,← d.leftIso_tensor v x y,← hf,← hg]
  simp only [comp_whiskerRight,whiskerLeft_comp,Category.assoc,Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc,← d.balance_tensor_assoc,whiskerLeft_hom_inv_assoc,Iso.inv_hom_id,Category.comp_id]

end TensorReassociation.BalancedMove

namespace PicardMultiplication.CoherentReassociation
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} (a : P.CoherentReassociation)
    (b : ∀ T : B, HalfBraiding (C := a.pieces) (a.marking.obj T))
local notation "H" => a.pieces
local notation "J" => a.marking
local notation "s" g:max T:max m:max => Iso.hom (unmark a b g T m)

theorem unmark_pair (g h : G) (T : B) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    s (g*h) T ((P.product g h).tensor.obj.toFunctor.obj (m,n)) ≫
        ((P.product g h).outer.rightIso m n T).hom =
      ((P.product g h).outer.leftIso T m n).hom ≫
        (P.product g h).tensor.obj.contract T (s g T m) (s h T n) := by
  rw [← Iso.eq_comp_inv]
  apply (P.tag (g*h)).map_injective
  simp only [BalancedBifunctor.contract_eq,Functor.map_comp,Category.assoc]
  rw [← P.tag_right a.val (s g T m) n,← P.tag_left a.val m (s h T n)]
  exact (a.unitMove T).contract_of_half (a.unitMark T) (b T)
    ((a.inclusion g).obj m) ((a.inclusion h).obj n) _ _ _
    (a.unmark_spec b g T m) (a.unmark_spec b h T n) (a.unmark_spec b (g*h) T _)

variable [BraidedCategory B]

/-- Pull a central marking back to the original multiplication data. -/
def charge (v : IsCentralMarking (J) b) : P.NeutralCharge where
  iso := a.unmark b
  natural g T _ _ f := a.unmark_natural b g T f
  charge g _ _ f m := (a.unmark_charge_iff b g f m).mpr (v.natural f _)
  pair := a.unmark_pair b
  tensor g T S m := (a.unmark_tensor_iff b g T S m).mpr (v.tensor T S _)

theorem charge_positive (v : IsCentralMarking (J) b) : (a.charge b v).Positive :=
  fun g T S m => (a.unmark_braided_test b g T S m).mpr
    (congrArg (· ▷ (a.inclusion g).obj m) (v.braided T S))

theorem half_charge (v : IsCentralMarking (J) b) : a.half (a.charge b v) = b := by
  funext T
  have h : (a.half (a.charge b v) T).β = (b T).β := by
    funext x
    obtain ⟨g,m⟩ := x
    apply Iso.ext
    have e := (Iso.eq_comp_inv _).mp (a.unmark_spec b g T m)
    rw [Category.assoc] at e
    exact e
  generalize a.half (a.charge b v) T = U, b T = V at *
  cases U
  cases V
  congr

theorem half_central (t : P.NeutralCharge) (h : t.Positive) :
    IsCentralMarking (J) (a.half t) where
  natural {X Y} f m := by
    obtain ⟨g,m⟩ := m
    apply (a.unmark_charge_iff (a.half t) g f m).mp
    simp only [a.unmark_half]
    exact t.charge g f m
  tensor X Y m := by
    obtain ⟨g,m⟩ := m
    apply (a.unmark_tensor_iff (a.half t) g X Y m).mp
    simp only [a.unmark_half]
    exact t.tensor g X Y m
  braided X Y := by
    let : (tensorRight (𝟙_ H)).Faithful := Functor.Faithful.of_iso (rightUnitorNatIso _).symm
    apply (tensorRight (𝟙_ H)).map_injective
    let x := 𝟙_ H
    apply (a.unmark_braided_test (a.half t) x.degree X Y x.obj).mp
    simp only [a.unmark_half]
    exact h _ X Y _

/-- The positive charge is exactly the extra data of a central marking. -/
def chargeEquiv :
    { t : P.NeutralCharge // t.Positive } ≃
      { b : ∀ T : B, HalfBraiding ((J).obj T) // IsCentralMarking (J) b } where
  toFun t := ⟨a.half t.val,a.half_central t.val t.property⟩
  invFun b := ⟨a.charge b.val b.property,a.charge_positive b.val b.property⟩
  left_inv t := by
    apply Subtype.ext
    have p : (a.charge (a.half t.val) (a.half_central t.val t.property)).iso = t.val.iso :=
      funext fun g => funext fun X => funext fun m => a.unmark_half g t.val X m
    suffices ∀ (U V : P.NeutralCharge), U.iso = V.iso → U = V from this _ _ p
    rintro ⟨i,_,_,_,_⟩ ⟨j,_,_,_,_⟩ h
    change i = j at h
    cases h
    rfl
  right_inv b := Subtype.ext (a.half_charge b.val b.property)

end PicardMultiplication.CoherentReassociation
end CatLib
