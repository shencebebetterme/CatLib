/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:18:48 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.CentralRotationAdjunction
public import CatLib.FusionCategory.Indicators.InductionMonodromyFamily
public import CatLib.FusionCategory.Indicators.GeneralizedIndicator

/-! # The generalized winding-one trace with an external central label -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    [IsFusionCategory ℂ (Center C)]

omit [IsFusionCategory ℂ (Center C)] in
private theorem external_word_frame (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (W : Center C) (V : C) (n : ℕ)
    {S : C} (e : S ≅ tensorPowerObject (Vᘁ : C) (n+1))
    (tail : S ≅ tensorPowerObject (Vᘁ : C) n ⊗ (Vᘁ : C))
    (head : (Vᘁ : C) ⊗ tensorPowerObject (Vᘁ : C) n ≅ S)
    (htail : tail ≪≫ whiskerLeftIso _ (ρ_ (Vᘁ : C)).symm ≪≫ powerCut (Vᘁ : C) n 1 (n+1) (by omega) = e)
    (hhead : whiskerRightIso (ρ_ (Vᘁ : C)) _ ≪≫ head ≪≫ e = powerCut (Vᘁ : C) 1 n (n+1) (by omega))
    {J : Type*} [Fintype J] (a : J → (𝟙_ C ⟶ W.1 ⊗ S)) (b : J → (W.1 ⊗ S ⟶ 𝟙_ C))
    (frame : ∀ f : 𝟙_ C ⟶ W.1 ⊗ S, ∑ j, (f ≫ b j) ≫ a j=f) :
    let T := (Vᘁ : C)
    let U := tensorPowerObject T n
    let tail' := W.1 ◁ tail.hom ≫ (α_ W.1 U T).inv
    let head' := (α_ T W.1 U).inv ≫ (W.2.β T).inv ▷ U ≫ (α_ W.1 T U).hom ≫ W.1 ◁ head.hom
    let R := centralRotationUnit p r ht T (Wᘁ : Center C) n
    ∑ j, rotateLastForm p (a j ≫ tail') ≫ head' ≫ b j = LinearMap.trace ℂ _ R.inv • 𝟙 (𝟙_ C) := by
  intro T U tail' head' R
  let D := (Wᘁ : Center C)
  let E := Linear.homCongr ℂ (Iso.refl D.1) e.symm ≪≫ₗ externalVectorEquiv ℂ W S
  let Q := E.conj R.inv
  let back (f : 𝟙_ C ⟶ W.1 ⊗ S) := rotateLastForm p (f ≫ tail') ≫ head'
  let H := powerCut T 1 n (n+1) (by omega)
  let L := powerCut T n 1 (n+1) (by omega)
  have h₁ : e.hom ≫ H.inv = head.inv ≫ (ρ_ T).inv ▷ U := by
    apply (cancel_mono H.hom).mp
    have he := congrArg Iso.hom hhead
    change (ρ_ T).hom ▷ U ≫ head.hom ≫ e.hom = H.hom at he
    simp only [Category.assoc, H.inv_hom_id]
    rw [←he]; simp
    exact Category.comp_id e.hom
  have h₂ : U ◁ (ρ_ T).inv ≫ L.hom = tail.inv ≫ e.hom := by
    have he := congrArg Iso.hom htail
    change tail.hom ≫ U ◁ (ρ_ T).inv ≫ L.hom = e.hom at he
    rw [←he,Iso.inv_hom_id_assoc]
  have fromE (v : 𝟙_ C ⟶ W.1 ⊗ S) : externalVector W (E.symm v ≫ e.inv) = v := by
    have h := E.apply_symm_apply v
    change (externalVectorEquiv ℂ W S) ((𝟙 _ ≫ E.symm v) ≫ e.inv) = v at h
    simpa only [Category.id_comp,externalVectorEquiv_apply] using h
  have forward (v : 𝟙_ C ⟶ W.1 ⊗ S) : R.val (E.symm (back v)) = E.symm v := by
    let g := E.symm (back v)
    have core : centralRotate D p T U ((g ≫ e.inv) ≫ head.inv) = (E.symm v ≫ e.inv) ≫ tail.hom := by
      apply (externalVectorEquiv ℂ W _).injective
      simp only [externalVectorEquiv_apply]
      rw [externalVector_postcomp,fromE]
      apply externalVector_centralRotate_back W p V U
      rw [externalVector_postcomp,fromE (back v)]
      dsimp only [back,tail',head']
      simp only [Category.assoc,←whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,Category.comp_id]
      rfl
    have len : g ≫ H.inv = (((g ≫ e.inv) ≫ head.inv) ≫ (ρ_ T).inv ▷ U) := by
      rw [Category.assoc,Category.assoc,←h₁,Iso.inv_hom_id_assoc]
    change (centralRotationUnit p r ht T D n).val g = _
    rw [centralRotationUnit_val]
    change centralRotate D p (tensorPowerObject T 1) U (g ≫ H.inv) ≫ L.hom = _
    rw [len,centralRotate_natural_first,Category.assoc,h₂,core]
    simp
  have inverse (v : 𝟙_ C ⟶ W.1 ⊗ S) : Q v = back v := by
    change E (R.inv (E.symm v))=_
    rw [←forward v]
    have cancel (x) : R.inv (R.val x)=x := by change ((R.inv * R.val) : Module.End ℂ _) x=x; rw [R.inv_val]; rfl
    rw [cancel,E.apply_symm_apply]
  have trace := rotationTrace_frame a b frame Q
  simp only [inverse,back,Category.assoc] at trace
  rwa [show LinearMap.trace ℂ _ Q=LinearMap.trace ℂ _ R.inv from LinearMap.trace_conj' R.inv E] at trace

variable [Fintype (SimpleClass C)]

/-- The negative winding formula. Inserting the monodromy of any central
object into the inverse-twist trace of induction gives the trace of the inverse
generalized rotation with dual central input on the full dual tensor word. -/
theorem induction_monodromy_inverseTwist_generalized_trace (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (W : Center C) (V : C) (n : ℕ) :
    let Z := centralInductionObj ℂ V
    let u := (End.of (r.θ.inv.app Z) ^ (n+1)).asHom
    let G := ∑ i : SimpleClass C,pivotalDimension ℂ p i.rep ^ 2
    let R := centralRotationUnit p r ht (Vᘁ : C) (Wᘁ : Center C) n
    ribbonTrace ℂ r Z (monodromyLoop p Z W ≫ u) = G * LinearMap.trace ℂ _ R.inv := by
  intro Z u G R
  let T := (Vᘁ : C)
  let S := appendTensor T n T
  let F := endFamilyComponent (inductionEndEquiv ℂ V V (endCounitSection ℂ V ≫ (monodromyLoop p Z W).f)) S
  let q := iterateEndRotation p n T F
  obtain ⟨e,tail,head,test,htail,hhead⟩ := iterated_rotation_coordinates V n
  let U := tensorPowerObject T n
  let tail' := W.1 ◁ tail.hom ≫ (α_ W.1 U T).inv
  let head' := (α_ T W.1 U).inv ≫ (W.2.β T).inv ▷ U ≫ (α_ W.1 T U).hom ≫ W.1 ◁ head.hom
  let F' := endFamilyComponent (unitFamily ℂ V) (W.1 ⊗ S)
  obtain ⟨m,a,b,frame,family⟩ := unitFamily_resolution ℂ (W.1 ⊗ S)
  have wrap : pivotalEndTrace p (F ≫ wordRotationTest V tail.hom head.hom) =
      pivotalEndTrace p (F' ≫ wordRotationTest V tail' head') := by
    dsimp only [F]
    rw [monodromyLoop_unitFamily,←centralTest_wordRotationTest]
    exact trace_monodromy_coefficient p W F' _
  have tr : η_ V T ≫ q ≫ ε_ V T = LinearMap.trace ℂ _ R.inv • 𝟙 (𝟙_ C) := by
    calc
      _ = pivotalEndTrace p (q ≫ ε_ V T ≫ η_ V T) := by
        rw [←pivotalEndTrace_unit p (η_ V T ≫ q ≫ ε_ V T),pivotalEndTrace_cyclic,Category.assoc]
      _ = pivotalEndTrace p (F ≫ wordRotationTest V tail.hom head.hom) := by
        rw [←test]; exact iterateEndRotation_trace p (Iso.ext (pivotal_unit_component p)) _ _ _ _
      _ = _ := wrap
      _ = ∑ j,pivotalEndTrace p ((V ◁ b j ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a j ▷ V) ≫
          wordRotationTest V tail' head') := by
        rw [show F'=_ from family V,Preadditive.sum_comp,pivotalEndTrace_sum]
      _ = _ := by
        simp_rw [wordRotationTest_rankOne p hs]
        exact external_word_frame p r ht W V n e tail head htail hhead a b frame
  rw [induction_monodromy_inverseTwist_contraction p hs r ht W V n]
  apply congrArg (G * ·)
  apply (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  change η_ V T ≫ q ≫ ε_ V T = _
  change _ = (algebraMap ℂ (End (𝟙_ C)) (LinearMap.trace ℂ _ R.inv)).asHom
  simpa [Algebra.algebraMap_eq_smul_one] using tr

omit [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] in
/-- The inverse-rotation trace is invariant under isomorphism of the central input. -/
theorem trace_inverse_centralRotation_iso (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    {Z W : Center C} (i : Z ≅ W) (V : C) (n : ℕ) :
    LinearMap.trace ℂ _ (centralRotationUnit p r ht V Z n).inv =
      LinearMap.trace ℂ _ (centralRotationUnit p r ht V W n).inv := by
  let R := centralRotationUnit p r ht V Z n
  let R' := centralRotationUnit p r ht V W n
  let E := Linear.homCongr ℂ ((Center.forget C).mapIso i) (Iso.refl (tensorPowerObject V (n+1)))
  have move (f) : R'.val (E f) = E (R.val f) := by
    dsimp only [R,R']; rw [centralRotationUnit_val,centralRotationUnit_val]
    let H := powerCut V 1 n (n+1) (by omega)
    let L := powerCut V n 1 (n+1) (by omega)
    let X := tensorPowerObject V 1
    let Y := tensorPowerObject V n
    change centralRotate W p X Y ((((i.inv.f ≫ f) ≫ 𝟙 _) ≫ H.inv)) ≫ L.hom =
      (i.inv.f ≫ (centralRotate Z p X Y (f ≫ H.inv) ≫ L.hom)) ≫ 𝟙 _
    simp only [Category.comp_id,Category.assoc,centralRotate,centralRotateWith_precomp]
  have inv (x) : R'.inv (R'.val x)=x := by change ((R'.inv*R'.val) : Module.End ℂ _) x=x;rw [R'.inv_val];rfl
  have cancel (x) : R.val (R.inv x)=x := by change ((R.val*R.inv) : Module.End ℂ _) x=x;rw [R.val_inv];rfl
  have eq : E.conj R.inv = R'.inv := by
    ext x
    change E (R.inv (E.symm x))=R'.inv x
    have h := move (R.inv (E.symm x))
    rw [cancel,E.apply_symm_apply] at h
    exact (inv _).symm.trans (congrArg (fun y => R'.inv y) h)
  exact (LinearMap.trace_conj' R.inv E).symm.trans (congrArg (LinearMap.trace ℂ _) eq)

/-- In the simple-label convention the negative winding trace is precisely
the generalized indicator of the dual label and the dual object. -/
theorem induction_monodromy_inverseTwist_generalizedIndicator (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (W : Center C) (i : SimpleClass (Center C)) (e : (Wᘁ : Center C) ≅ i.rep) (V : C) (n : ℕ) :
    let Z := centralInductionObj ℂ V
    let u := (End.of (r.θ.inv.app Z) ^ (n+1)).asHom
    ribbonTrace ℂ r Z (monodromyLoop p Z W ≫ u) =
      (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep ^ 2) * generalizedIndicator p r ht i (Vᘁ : C) n (-1) := by
  intro Z u
  rw [induction_monodromy_inverseTwist_generalized_trace p hs r ht W V n,
    trace_inverse_centralRotation_iso p r ht e]
  simp only [generalizedIndicator,zpow_neg_one,generalizedRotationUnit]
  rfl

end CatLib
