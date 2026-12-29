/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:25:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNeutralCrossing

/-! # Recovering Picard modules from positively charged sectors

The comparison between the left and right translations identifies
positive induction with right translation in the dual category. Hence
a positive system of charges gives an invertible left module in every
degree, with no nondegeneracy hypothesis on the braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.NeutralCharge
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear DualModuleCategory PositiveAction
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule
  actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C]
    {P : PicardMultiplication k G C} (b : P.NeutralCharge) (g : G)
local notation "M" => FiniteSemisimpleBimoduleCategory.carrier (P.piece g)
local notation "I" => positiveInduction k C M
local notation "R" => sectionRight C ⋙ FiniteSemisimpleBimoduleCategory.rightActionDual (P.piece g)

/-- Moving a neutral object through the sector, as a morphism of left module functors. -/
def Positive.inductionComponent (hb : b.Positive) (X : C) : (I).obj X ≅ (R).obj X := by
  let S := ((I).obj X).unmop.obj
  let T := ((R).obj X).unmop.obj
  let a : S.toFunctor ≅ T.toFunctor := NatIso.ofComponents (b.iso g X)
    (fun f => b.natural g X f)
  have h : IsModuleNatTrans C (F := S.toFunctor) (G := T.toFunctor) a.hom := by
    intro Y m
    change (centralActionIso ((Center.ofBraided C).obj X) Y m).inv ≫
      (b.iso g X (Y ⊙ₗ m)).hom = _
    rw [hb g X Y m, Iso.inv_hom_id_assoc]
    rfl
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := S) (G := T) a h
    (IsModuleNatTrans.inv (C := C) (F := S.toFunctor) (G := T.toFunctor) a h))).mop

/-- The induction comparison, natural in the neutral object. -/
def Positive.inductionIso (hb : b.Positive) : I ≅ R :=
  NatIso.ofComponents (hb.inductionComponent b g) fun f => by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    exact b.charge g f m

variable [IsAlgClosed k] [CharZero k]

/-- The sector is an invertible left module with its original underlying category. -/
def Positive.picard (hb : b.Positive) (g : G) : PicardModule k C := by
  let h := P.hasInverse g
  let := h.rightActionDual_isEquivalence
  have e : (positiveInduction k C (P.piece g).carrier).IsEquivalence := Functor.isEquivalence_of_iso (hb.inductionIso b g).symm
  have ex : IsExactModuleAction C (P.piece g).carrier :=
    fun _ _ _ => projective_of_semisimple (P.piece g).semisimple _
  exact ⟨(P.piece g).carrier,ex,h.moritaDual.indecomposable_of_finiteTensor ex,(inductions_iff k C _).mp e⟩

end CatLib.PicardMultiplication.NeutralCharge
