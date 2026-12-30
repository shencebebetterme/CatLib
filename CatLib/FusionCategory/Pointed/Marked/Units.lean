/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:02:59 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.PreMetricIdentification
public import CatLib.FusionCategory.MarkedEquivalence

/-! # Intrinsic action of a pointed braided tensor functor on units -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}

abbrev asBraided (C : PointedBraidedFusion k) : BraidedFusionCategory k C.carrier :=
  BraidedFusionCategory.ofExisting k C.carrier

abbrev U (C : PointedBraidedFusion k) := (Skeleton C.carrier)ˣ

def units {C D : PointedBraidedFusion k} (f : C ⟶ D) : U C →* U D :=
  Quotient.lift (fun a : Arrow C D => Units.map (Skeleton.monoidHom a.F)) (by
    rintro a b ⟨e,_⟩
    exact MonoidHom.ext fun x => Units.ext (toSkeleton_eq_toSkeleton_iff.mpr ⟨e.app _⟩)) f

theorem units_rep (a : Arrow C D) (x : U C) :
    Nonempty (a.F.obj (rep x) ≅ rep (units (Quotient.mk' a : C ⟶ D) x)) :=
  ⟨(fromSkeletonToSkeletonIso _).symm⟩

theorem units_comp (f : C ⟶ D) (g : D ⟶ E) (x : U C) :
    units (f ≫ g) x = units g (units f x) := by
  induction f,g using Quotient.inductionOn₂ with | _ a b =>
  exact Units.ext (toSkeleton_eq_toSkeleton_iff.mpr
    ⟨b.F.mapIso (fromSkeletonToSkeletonIso (a.F.obj (rep x))).symm⟩)

@[simp] theorem units_id (x : U C) : units (𝟙 C) x = x :=
  Units.ext (toSkeleton_fromSkeleton_obj _)

def unitEquiv (e : C ≅ D) : U C ≃* U D :=
  MonoidHom.toMulEquiv (units e.hom) (units e.inv)
    (MonoidHom.ext fun x => by rw [MonoidHom.comp_apply,← units_comp,e.hom_inv_id,units_id]; rfl)
    (MonoidHom.ext fun x => by rw [MonoidHom.comp_apply,← units_comp,e.inv_hom_id,units_id]; rfl)

theorem units_model {M N : AbelianThreeCocycle.FusionModel k} (f : M ⟶ N) (a : M.G) :
    units (FusionModel.inclusion.map f)
      (TwistedGradedVec.gradingGroupEquiv M.cocycle.val.1 (Laws.pentagon M.cocycle.property) a) =
    TwistedGradedVec.gradingGroupEquiv N.cocycle.val.1 (Laws.pentagon N.cocycle.property)
      ((FusionModel.traceFunctor.map f).val a) := by
  induction f using Quotient.inductionOn with | _ F =>
  exact ((TwistedGradedVec.gradingGroupEquiv N.cocycle.val.1
    (Laws.pentagon N.cocycle.property)).apply_symm_apply _).symm

variable [IsAlgClosed k]

theorem units_injective : Function.Injective (units (C := C) (D := D)) := by
  intro f g h
  let J := FusionModel.inclusion (k := k)
  let M := J.objPreimage C
  let N := J.objPreimage D
  let i : J.obj M ≅ C := J.objObjPreimageIso C
  let j : J.obj N ≅ D := J.objObjPreimageIso D
  have eq : J.preimage (i.hom ≫ f ≫ j.inv) = J.preimage (i.hom ≫ g ≫ j.inv) := by
    apply FusionModel.traceFunctor.map_injective
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply (TwistedGradedVec.gradingGroupEquiv N.cocycle.val.1 (Laws.pentagon N.cocycle.property)).injective
    rw [← units_model,← units_model]
    simp only [J,Functor.map_preimage,units_comp,h]
  replace eq := congrArg J.map eq
  rw [Functor.map_preimage,Functor.map_preimage] at eq
  exact (cancel_mono j.inv).mp ((cancel_epi i.hom).mp eq)

end CatLib.PointedBraidedFusion
