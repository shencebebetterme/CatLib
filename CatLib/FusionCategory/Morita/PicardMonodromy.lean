/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:42:22 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPositiveChange
public import CatLib.TensorCategory.Center.PicardAutomorphisms

/-! # Negative induction and the monodromy of a Picard automorphism

The positive right lineator on a negative induction functor is precisely the
right lineator of the central action. Thus the change of transport is computed
by central monodromy. Testing on the negative section gives inverse monodromy
for the original braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction FusionCenter
open Functor.LaxLeftLinear DualModuleCategory FiniteSemisimpleBimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction ActionEnd.exactLeft ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] {C : Type (max z u)} [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C] (M : PicardModule k C)
local notation "N" => reverseBraided (A := C)
local notation "I" => negativeInduction k C M.carrier
local notation "T" => M.centralTransport

/-- The positive bimodule lift of negative induction is the action of
the corresponding object of the negative central section. -/
def negativeLift (X : C) :
    (M.positiveLift M).obj ((I).obj (mop X)).unmop.obj ≅
      (M.fusionBimodule.centralEndofunctor.obj ((N).obj X)).unmop := by
  let A := (M.positiveLift M).obj ((I).obj (mop X)).unmop.obj
  refine BimoduleFunctor.isoMk (Iso.refl A.toFunctor) ?_ ?_
  · exact BimoduleFunctor.Hom.left (𝟙 A)
  · intro Y m
    change (centralActionIso ((N).obj X) Y.unmop m).inv ≫ 𝟙 _ =
      Y.unmop ⊴ₗ 𝟙 (X ⊙ₗ m) ≫ (centralActionIso ((Center.ofBraided C).obj Y.unmop) X m).hom
    rw [Category.comp_id, actionHomRight_id, Category.id_comp]
    exact Category.assoc (αₗ Y.unmop X m).inv ((β_ Y.unmop X).hom ⊵ₗ m) (αₗ X Y.unmop m).hom

/-- The invertible object determined by a module automorphism acts on
its positive bimodule lift by the negative central section. -/
theorem lift_iso_negative (e : ModuleEquivalence C M.carrier M.carrier)
    {X : C} (h : (M.autEquiv (Aut.of (asIso (ofEquivalence e)))).val = toSkeleton X) :
    Nonempty ((M.bimoduleEquivalence M e).functor ≅
      (M.fusionBimodule.centralEndofunctor.obj ((N).obj X)).unmop) := by
  have eq := (M.negative_aut (Aut.of (asIso (ofEquivalence e))) X).mp h
  obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp
    (show toSkeleton (dualObject e) = toSkeleton ((I).obj (mop X)) from eq)
  let t := (rightExactModuleFunctor C M.carrier M.carrier k).ι.mapIso i.unmop
  exact ⟨(M.positiveLift M).mapIso t ≪≫ negativeLift.{u,z} M X⟩

variable [IsAlgClosed k] [CharZero k]
local instance : M.fusionBimodule.rightActionDual.IsEquivalence :=
  (hasInverse.{u,z} M).rightActionDual_isEquivalence

/-- A central translation by W changes transport by the source monodromy
of W, followed by the transport functor. -/
theorem centralChange_monodromy
    (J : BimoduleCategoryEquivalence C C M.fusionBimodule.carrier M.fusionBimodule.carrier)
    {W : Center C} (w : IsTensorInvertible W)
    (i : J.functor ≅ (M.fusionBimodule.centralEndofunctor.obj W).unmop) (Z : Center C) :
    (centralChange.{u,z} M J).hom.app Z =
      (T).map ((centerMonodromyEquiv k C ((isTensorInvertible_iff_isUnit W).mp w).unit).app Z) := by
  let s := centerMonodromyEquiv k C ((isTensorInvertible_iff_isUnit W).mp w).unit
  let b := reindexTranslation M.translation (centralChange.{u,z} M J)
  have h := (M.fusionBimodule.centralEndofunctor_preserves_iff_monodromy
    M.translation b w).mp ((centralChange_preserved.{u,z} M J).of_iso i)
  have a : b.Intertwines M.translation (centralChange.{u,z} M J).hom :=
    reindexTranslation_app M.translation (centralChange.{u,z} M J)
  have d : b.Intertwines M.translation (Functor.whiskerRight s.val.asIso.hom (T)) :=
    fun U m => (b.naturality_center (s.app U) m).symm.trans (h U m).symm
  exact NatTrans.congr_app (a.unique (hasInverse.{u,z} M) d) Z

/-- Restricting the central monodromy of a negative object to the negative
section inverts the double braiding of the base. -/
theorem negative_monodromy {X : C} (hx : IsTensorInvertible X) (Y : C) :
    let w := hx.map (N)
    (centerMonodromyEquiv k C ((isTensorInvertible_iff_isUnit ((N).obj X)).mp w).unit).app
      ((N).obj Y) = (N).map (((TensorIdentityAut.ofInvertible hx)⁻¹).app Y) := by
  let w := hx.map (N)
  let s := centerMonodromyEquiv k C ((isTensorInvertible_iff_isUnit ((N).obj X)).mp w).unit
  let a := TensorIdentityAut.ofInvertible hx
  let := hx.isEquivalence_tensorLeft
  apply Center.ext
  change (s.app ((N).obj Y)).f = (a⁻¹).app Y
  apply (tensorLeft X).map_injective
  have h : X ◁ (s.app ((N).obj Y)).f = (β_ Y X).inv ≫ (β_ X Y).inv :=
    centerMonodromyEquiv_spec k w ((N).obj Y)
  change X ◁ (s.app ((N).obj Y)).f = X ◁ (a⁻¹).app Y
  apply (cancel_epi (X ◁ a.app Y)).mp
  rw [h, ← whiskerLeft_comp X (a.app Y) ((a⁻¹).app Y), TensorIdentityAut.app_inv,
    whiskerLeft_id, TensorIdentityAut.ofInvertible_spec hx]
  simp only [doubleBraiding, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- The action of a Picard automorphism on the transported negative
section is inverse monodromy for its class under negative induction. -/
theorem centralChange_negative (e : ModuleEquivalence C M.carrier M.carrier) (Y : C) :
    (centralChange.{u,z} M (M.bimoduleEquivalence M e)).hom.app ((N).obj Y) =
      (T).map ((N).map (((TensorIdentityAut.monodromyHom C
        (M.autEquiv (Aut.of (asIso (ofEquivalence e)))))⁻¹).app Y)) := by
  let u := M.autEquiv (Aut.of (asIso (ofEquivalence e)))
  let X := (fromSkeleton C).obj u.val
  have hx : IsTensorInvertible X := TensorIdentityAut.invertibleRepresentative u
  obtain ⟨i⟩ := lift_iso_negative.{u,z} M e (X := X) (toSkeleton_fromSkeleton_obj u.val).symm
  exact (centralChange_monodromy.{u,z} M _ (hx.map (N)) i ((N).obj Y)).trans
    (congrArg (T).map (negative_monodromy.{u,z} hx Y))

end CatLib.PicardModule
