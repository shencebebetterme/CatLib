/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:41:21 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Perron
public import CatLib.FusionCategory.Dimension.NondegenerateCategorical
public import CatLib.FusionCategory.Dimension.CategoricalJoin
public import CatLib.FusionCategory.Dimension.CentralizingImages
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # Intrinsic dimension signatures for ordinary and relative Witt classes -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

attribute [local instance] centerRigid
set_option maxHeartbeats 1100000

def intrinsic (C : Type*) [Category* C] [BraidedFusionCategory ℂ C] : ℂ :=
  categoricalDimOfIso ℂ (fun i : SimpleClass C => drinfeldIso i.rep)

theorem positive (C : Type*) [Category* C] [BraidedFusionCategory ℂ C] :
    Positive (intrinsic C) := dimension _

theorem intrinsic_of_pu {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (pu : IsPseudoUnitary C) : intrinsic C = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨e,he⟩ := pu
  exact (categoricalDimOfIso_independent ℂ _ e).trans he

theorem svec : intrinsic (SVec ℂ) = 2 := by
  let := SimpleClass.fintype ℂ (SVec ℂ)
  have pu : IsPseudoUnitary (SVec ℂ) :=
    IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral ⟨2,by rw [SVec.globalFPDim]; norm_num⟩
  rw [intrinsic_of_pu pu, SVec.globalFPDim, Complex.ofReal_ofNat]

theorem prod {X Y Z : SuperWitt.Model ℂ} (p : SuperWitt.Product X Y Z) :
    intrinsic X.C * intrinsic Y.C = intrinsic Z.C * 2 := by
  let := SimpleClass.fintype ℂ Z.C
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ (SVec ℂ)
  have e := p.L.categoricalDim_mul_eq_sup_mul_inf p.R
  rw [p.generate, p.intersection, ClosedSimpleClasses.categoricalDim_top
    (fun i : SimpleClass Z.C => drinfeldIso i.rep),
    FusionImage.categoricalDim ℂ _ _ (fun i : SimpleClass X.C => drinfeldIso i.rep),
    FusionImage.categoricalDim ℂ _ _ (fun i : SimpleClass Y.C => drinfeldIso i.rep),
    FusionImage.categoricalDim ℂ _ _ (fun i : SimpleClass (SVec ℂ) => drinfeldIso i.rep)] at e
  rw [← svec]
  exact e

theorem center {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    (T : SuperWitt.Over ℂ C) :
    ∃ x, Positive x ∧ 2 * intrinsic T.center.C = x ^ 2 := by
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let := SimpleClass.fintype ℂ (SVec ℂ)
  let s := simpleDoubleDualIso (C := C) ℂ
  let t := fun i : SimpleClass (Center C) => drinfeldIso i.rep
  let a := fun i : SimpleClass (SVec ℂ) => drinfeldIso i.rep
  let D := FusionImage.classes ℂ T.j.F T.j.ff
  have e := D.categoricalDim_mul_centralizer_of_ambient_nondegenerate
    (isMugerNondegenerate_center ℂ (C := C))
  rw [ClosedSimpleClasses.categoricalDim_top t, center_dimension_square s t,
    D.centralizer.categoricalDim_eq_intrinsic (fun i => drinfeldIso i.rep)] at e
  unfold D at e
  rw [FusionImage.categoricalDim ℂ _ _ a] at e
  refine ⟨_, dimension s, ?_⟩
  rw [← svec]
  exact e

variable (σ : ℂ ≃+* ℂ)

def cat : WittGroup ℂ →+ Signs :=
  Witt.descend (fun X => value σ (intrinsic X.C)) {
    equiv := fun X Y e => congrArg (value σ)
      (categoricalDimOfIso_equivalence ℂ _ _ e.equiv)
    add := fun X Y Z p => by
      rw [(positive X.C).add σ (positive Y.C)]
      exact congrArg (value σ) (p.categoricalDimOfIso_mul _ _ _).symm
    zero := fun C _ _ => by
      let := FusionCategory.center ℂ C
      let := SimpleClass.fintype ℂ C
      let s := simpleDoubleDualIso (C := C) ℂ
      unfold intrinsic
      rw [center_dimension_square s, (dimension s).zero] }

@[simp] theorem cat_class (X : Witt.Model ℂ) :
    cat σ (Witt.classOf X) = value σ (intrinsic X.C) := Witt.descend_classOf _ _ _

def superCat : SuperWittGroup ℂ →+ Signs :=
  SuperWitt.descend (fun X => value σ (intrinsic X.C) + value σ 2) {
    equiv := fun X Y e => congrArg (fun x => value σ x + value σ 2)
      (categoricalDimOfIso_equivalence ℂ _ _ e.equiv)
    add := fun X Y Z p => relative σ (positive X.C) (positive Y.C) (positive Z.C) (prod p)
    zero := fun C _ _ T => by
      obtain ⟨x,h,e⟩ := center T
      rw [(positive T.center.C).add σ two, mul_comm, e, h.zero] }

@[simp] theorem superCat_class (X : SuperWitt.Model ℂ) :
    superCat σ (SuperWitt.classOf X) = value σ (intrinsic X.C) + value σ 2 :=
  SuperWitt.descend_classOf _ _ _

theorem cat_eq_fp (X : Witt.Model ℂ) (pu : IsPseudoUnitary X.C) :
    cat σ (Witt.classOf X) = fp σ (Witt.classOf X) := by
  rw [cat_class, fp_class, intrinsic_of_pu pu]

end CatLib.Signature
