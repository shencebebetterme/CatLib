/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:12:17 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralLineProduct
public import CatLib.FusionCategory.Pointed.PreMetricIdentification

/-! # Braided realization of a metric extension as a twisted center -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec PointedBraiding
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

namespace CentralLine
variable {h : IsAssociatorCocycle β}

omit [Finite B] in
theorem self_scalar (P : CentralLine h) {t : kˣ}
    (e : (β_ P.obj P.obj).hom = (t : k) • 𝟙 (P.obj ⊗ P.obj)) : t = P.c P.z := by
  have := P.flux
  obtain ⟨v,hv⟩ := exists_ne (0 : P.obj.1.obj.obj ⟨P.z⟩)
  have ne : pureTensor P.obj.1.obj P.obj.1.obj rfl v v ≠ 0 := fun eq =>
    tmul_ne_zero_of_ne_zero k hv hv
      (convolutionι_injective P.obj.1.obj P.obj.1.obj (rfl : P.z*P.z=P.z*P.z)
        (eq.trans (map_zero _).symm))
  have a := congrArg (fun f : P.obj ⊗ P.obj ⟶ P.obj ⊗ P.obj =>
    f.f.hom.app ⟨P.z*P.z⟩ (pureTensor P.obj.1.obj P.obj.1.obj rfl v v)) e.symm
  have b := centralTransport_pure P.obj P.obj.1 (P.central P.z) rfl v v
  rw [P.acts P.z v,pureTensor_smul_right] at b
  exact Units.ext (smul_left_injective k ne (a.trans b))

end CentralLine
namespace LagrangianExtension
variable [IsAlgClosed k] [CharZero k]
variable (X : LagrangianExtension k B)

/-- Every braided graded realization of this metric group is braided
equivalent to the actual center of the descended pointed category. -/
theorem braided_center (v : cocycles X.E kˣ) (diag : ∀ x, v.val.2 x x = X.form.q x)
    (t : QuotientTwist X.p X.form.q β) :
    letI := twistedBraiding v.property
    Nonempty (LinearBraidedEquivalence k (Vec v) (Center (TwistedGradedVec β t.cocycle))) := by
  let := twistedBraiding v.property
  let h := t.cocycle
  have s := t.soft X.surjective
  let C := Center (TwistedGradedVec β h)
  let := fusionCategory_center k (TwistedGradedVec β h)
  let := FusionCategory.ofExisting k C
  let := PointedFusionCategory.ofExisting k C ((CentralLine.pointed_iff h).mpr ⟨inferInstance,s⟩)
  let := PointedBraiding.finiteUnits k C
  obtain ⟨i,_,q⟩ := X.equivalent_extension h t.normalized s t
  let f := i.trans (CentralLine.mulEquiv h)
  have same (x : X.E) : (fusionForm k C).q (f x) = v.val.2 x x := by
    let P : CentralLine h := i x
    have e : Nonempty (P.obj ≅ rep (f x)) :=
      toSkeleton_eq_toSkeleton_iff.mp (toSkeleton_fromSkeleton_obj _).symm
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    have eq := self_spec_of_iso (split_of_isAlgClosed C k) e.some
    exact (P.self_scalar eq).trans ((q x).trans (diag x).symm)
  obtain ⟨G,gp,fin,w,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k C
  let := twistedBraiding w.property
  obtain ⟨e,r⟩ := fusionForm_of_presentation w E
  let j := f.trans e.symm
  have eq (x : X.E) : v.val.2 x x = w.val.2 (j x) (j x) := by
    rw [r,← same]
    exact congrArg (fusionForm k C).q (e.apply_symm_apply (f x)).symm
  exact ⟨(equivalenceOfIsometry v w j eq).trans E⟩

/-- The marked quotient associator homomorphism. -/
def toH3 (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    Classes k B →* ScalarH3 B kˣ :=
  (ScalarH3.soft B kˣ).subtype.comp (softEquiv k B).toMonoidHom

/-- Davydov–Simmons, Corollary 3.2.3. -/
theorem exact_sequence :
    Function.Injective (toH3 k B) ∧
    (toH3 k B).range = (ScalarH3.alternation B kˣ).ker ∧
    Function.Surjective (ScalarH3.alternation B kˣ) := by
  refine ⟨Subtype.val_injective.comp (softEquiv k B).injective,?_,ScalarH3.alternation_surjective⟩
  ext a
  exact ⟨by rintro ⟨x,rfl⟩; exact (softEquiv k B x).property,fun h =>
    ⟨(softEquiv k B).symm ⟨a,h⟩,congrArg Subtype.val ((softEquiv k B).apply_symm_apply ⟨a,h⟩)⟩⟩

end LagrangianExtension
end CatLib
