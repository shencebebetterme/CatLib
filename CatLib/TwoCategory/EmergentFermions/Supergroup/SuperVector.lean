/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Models.GradedVec.Scalar.SVecBridge
public import CatLib.Models.GradedVec.Scalar.SuperLine
/-
Super vector spaces are the representations of a group of order two.
-/
public import CatLib.TwoCategory.Classification.Parity
public import CatLib.FusionCategory.TannakianPart
public import CatLib.TwoCategory.EmergentFermions.Deligne.SuperTannakian
public import CatLib.TwoCategory.EmergentFermions.PointParticles.Parity
public import CatLib.TwoCategory.EmergentFermions.Supergroup.Fermionic
public import CatLib.TensorCategory.GroupTheoretical.SuperTannakian

@[expose] public section
open CatLib
/-!
# Super vector spaces as representations

Over a field of characteristic zero, the category of super vector spaces is
the category of representations of a group of order two, with the exchange of tensor factors signed
by the generator. The parity of super vector spaces is the action of the generator.

## Main results

* `CatLib.HigherCategory.EmergentFermions.isParity_superVec`
* `CatLib.HigherCategory.EmergentFermions.superVec_equivalence`
-/

open CategoryTheory MonoidalCategory CatLib.TensorCategory CatLib.TwoCategory Functor.LaxMonoidal

universe u

noncomputable section
namespace CatLib.HigherCategory.EmergentFermions

variable (k : Type u) [Field k]

/-- The parity of super vector spaces is `-1` on the odd line. -/
theorem isParity_superVec :
    IsParity fun V : (VecG.superVec k) => (CatLib.TwoCategory.parity k).toIdInvolution.app V where
  natural f := (CatLib.TwoCategory.parity k).toIdInvolution.naturality f
  unit := (CatLib.TwoCategory.parity k).unit
  simple V _ hV := by
    obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := VecG.iso_unit_or_fermionLine_of_simple V
    · exact hV.elim i
    · have h1 : (CatLib.TwoCategory.parity k).toIdInvolution.app (VecG.fermionLine k) = -𝟙 _ :=
        VecG.parityMap_odd k
      rw [← cancel_mono i.hom]
      refine ((CatLib.TwoCategory.parity k).toIdInvolution.naturality i.hom).symm.trans ?_
      rw [h1]
      simp

open SuperVectorSpaces

variable [CharZero k]

/-- On the representation model the signed flip is exactly the Koszul braiding. -/
theorem superBraiding_generator (hv : generator.{u} ∈ Subgroup.center ParityGroup)
    (X Y : SVec k) :
    FDRep.superBraiding generator hv (k := k) X Y = (β_ X Y).hom := by
  have h (X Y : FDRep k ParityGroup.{u}) : FDRep.superBraiding generator hv (k := k) X Y =
      Parity.sign k (FDRep.parity generator hv X) (FDRep.parity generator hv Y) ≫
        (β_ (X : FDRep k ParityGroup.{u}) (Y : FDRep k ParityGroup.{u})).hom :=
    by rw [parity_sign_eq_signTwist]; exact (Linear.smul_comp _ _ _ _ _ _).symm
  exact h X Y

/-- The coordinate equivalence identifies the chosen parity generator and its
signed braiding. This also specifies the equivalence without any reconstruction
or algebraic closure hypothesis. -/
theorem superVec_equivalence :
    let e : VecG.superVec k ≌ FDRep k ParityGroup.{u} := (VecG.sVecEquivalence k).equiv
    let hv : generator.{u} ∈ Subgroup.center ParityGroup := Subgroup.mem_center_iff.mpr
      fun _ => mul_comm _ _
    ∃ (_ : e.functor.Monoidal), e.functor.Linear k ∧
      (∀ X Y, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
        FDRep.superBraiding generator hv (e.functor.obj X) (e.functor.obj Y) ≫ μ e.functor Y X) ∧
      ∀ X, e.functor.map ((CatLib.TwoCategory.parity k).toIdInvolution.app X) =
        FDRep.parity generator hv (e.functor.obj X) := by
  let F := (VecG.sVecEquivalence k).equiv.functor
  refine ⟨inferInstanceAs F.Monoidal, inferInstanceAs (F.Linear k), fun X Y => ?_,
    fun X => VecG.sVecEquivalence_parity X⟩
  exact (Functor.LaxBraided.braided (F := F) X Y).trans
    (congrArg (· ≫ μ F Y X) (superBraiding_generator k _ (F.obj X) (F.obj Y)).symm)

end CatLib.HigherCategory.EmergentFermions
