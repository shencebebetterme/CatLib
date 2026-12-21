/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:04:03 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Units

/-! # Functoriality of the intrinsic self-braiding scalar -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
variable [IsAlgClosed k]
local instance finiteU (C : PointedBraidedFusion k) : Finite (U C) := finiteUnits k C.carrier

local instance commU (C : PointedBraidedFusion k) : CommGroup (U C) :=
  inferInstanceAs (CommGroup (Skeleton C.carrier)ˣ)

abbrev Q (C : PointedBraidedFusion k) : PreMetricForm k (U C) :=
  fusionForm k C.carrier

abbrev scalar (C : PointedBraidedFusion k) : U C → kˣ := (Q C).q

theorem q_spec (C : PointedBraidedFusion k) (x : U C) {X : C.carrier}
    (e : X ≅ rep x) : (β_ X X).hom = (scalar C x : k) • 𝟙 _ := by
  let : Simple (𝟙_ C.carrier) := FusionCategory.simpleUnit k
  exact self_spec_of_iso (split_of_isAlgClosed C.carrier k) e

theorem q_unique (C : PointedBraidedFusion k) (x : U C) {X : C.carrier}
    (e : X ≅ rep x) (a : kˣ) (h : (β_ X X).hom = (a : k) • 𝟙 _) : scalar C x = a := by
  let : Simple (𝟙_ C.carrier) := FusionCategory.simpleUnit k
  have t := (invertible x).of_iso e.symm
  let := (t.tensor t).simple
  have ne : 𝟙 (X ⊗ X) ≠ 0 := fun z => Simple.not_isZero _ ((Limits.IsZero.iff_id_eq_zero _).mpr z)
  exact Units.ext (smul_left_injective k ne ((q_spec C x e).symm.trans h))

theorem q_map (f : C ⟶ D) (x : U C) : scalar D (units f x) = scalar C x := by
  induction f using Quotient.inductionOn with | _ a =>
  apply q_unique D _ (units_rep a x).some
  apply (cancel_mono (Functor.LaxMonoidal.μ a.F (rep x) (rep x))).mp
  rw [← Functor.LaxBraided.braided,q_spec C x (Iso.refl _),a.F.map_smul,a.F.map_id,
    Linear.comp_smul,Category.comp_id,Linear.smul_comp,Category.id_comp]

abbrev lines (M : FusionModel k) : M.G ≃* U M.category :=
  TwistedGradedVec.gradingGroupEquiv M.cocycle.val.1 (Laws.pentagon M.cocycle.property)

theorem q_lines (M : FusionModel k) (a : M.G) :
    scalar M.category (lines M a) = M.cocycle.val.2 a a := by
  have e : Nonempty ((show M.category.carrier from GradedVec.line k a) ≅ rep (lines M a)) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [rep,toSkeleton_fromSkeleton_obj]
    exact (TwistedGradedVec.gradingGroupEquiv_val _ _).symm
  exact q_unique _ _ e.some _ (self_line M.cocycle a)

theorem units_full_model (M N : FusionModel k) (p : U M.category →* U N.category)
    (e : ∀ x, scalar N.category (p x) = scalar M.category x) :
    ∃ f : M.category ⟶ N.category, units f = p := by
  let t := (lines N).symm.toMonoidHom.comp (p.comp (lines M).toMonoidHom)
  have h (x : M.G) : M.quadratic.form.q x = N.quadratic.form.q (t x) := by
    change M.cocycle.val.2 x x = N.cocycle.val.2 (t x) (t x)
    rw [← q_lines,← q_lines,show lines N (t x) = p (lines M x) from
      (lines N).apply_symm_apply _,e]
  let f : M ⟶ N := FusionModel.traceFunctor.preimage ⟨t,h⟩
  refine ⟨FusionModel.inclusion.map f,MonoidHom.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := (lines M).surjective y
  refine (units_model f x).trans ?_
  rw [show FusionModel.traceFunctor.map f = ⟨t,h⟩ from Functor.map_preimage _ _]
  exact (lines N).apply_symm_apply _

theorem units_full (p : U C →* U D) (e : ∀ x, scalar D (p x) = scalar C x) :
    ∃ f : C ⟶ D, units f = p := by
  let J := FusionModel.inclusion (k := k)
  let i := J.objObjPreimageIso C
  let j := J.objObjPreimageIso D
  let t := (units j.inv).comp (p.comp (units i.hom))
  obtain ⟨f,h⟩ := units_full_model (J.objPreimage C) (J.objPreimage D) t (fun x =>
    (q_map j.inv _).trans ((e _).trans (q_map i.hom x)))
  refine ⟨i.inv ≫ f ≫ j.hom,MonoidHom.ext fun x => ?_⟩
  rw [units_comp,units_comp,h]
  change units j.hom (units j.inv (p (units i.hom (units i.inv x)))) = p x
  rw [← units_comp,← units_comp,i.inv_hom_id,j.inv_hom_id,units_id,units_id]

end CatLib.PointedBraidedFusion
