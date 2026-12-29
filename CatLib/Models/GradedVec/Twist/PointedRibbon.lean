/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:28:48 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.BraidedClassification
public import CatLib.Models.GradedVec.Twist.DoubleRibbon
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Ribbon.MonodromyTrace
public import CatLib.TensorCategory.Ribbon.SMatrix
import CatLib.FusionCategory.Symmetric.PowerTrace
import CatLib.Models.GradedVec.LineDecomposition
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # The normalized ribbon structure of a braided pointed model

For an abelian three-cocycle `(ω,c)` the twist on the degree-`a` line
is `c a a`. The Hopf-link matrix is the polarization of this diagonal.
The proof of modularity uses independence of multiplicative characters
as in EGNO, *Tensor Categories*, Example 8.13.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- The columns of a metric polarization are distinct characters, so the
matrix `(b(a,b))` is nonsingular. -/
theorem PreMetricForm.IsMetric.det_ne_zero {k G : Type*} [Field k] [CommGroup G]
    [Fintype G] [DecidableEq G] {Q : PreMetricForm k G} (h : Q.IsMetric) :
    (Matrix.of Q.pointedS).det ≠ 0 := by
  let χ (x : G) : G →* kˣ := MonoidHom.mk' (fun a => polarization Q.q a x)
    (fun a b => Q.polar_mul a b x)
  let f (x : G) := (Units.coeHom k).comp (χ x)
  have hinj : Function.Injective f := by
    intro x y e
    apply div_eq_one.mp
    apply h
    intro a
    change χ a (x/y) = 1
    rw [map_div, div_eq_one]
    apply Units.ext
    rw [show (χ a x : k) = Q.pointedS a x from Q.pointedS_comm x a,
      show (χ a y : k) = Q.pointedS a y from Q.pointedS_comm y a]
    exact DFunLike.congr_fun e a
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_col_iff_isUnit.mp ((linearIndependent_monoidHom G k).comp f hinj))).ne_zero

namespace FusionCenter
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [IsFusionCategory k C]

/-- Closing a scalar self-crossing gives the twist. Its scalar includes
the pivotal dimension, which can be negative even for an invertible simple. -/
theorem pivotalTwist_eq_dimension_mul_self (p : PivotalStructure C) (X : C) [Simple X]
    (b : k) (hc : (β_ X X).hom = b • 𝟙 _) :
    (pivotalBraidingTwist p).θ.hom.app X = (pivotalDimension k p X * b) • 𝟙 X := by
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k
    (show X ⟶ X from (pivotalBraidingTwist p).θ.hom.app X)
  let Y := (Xᘁ : C)
  have e : pivotalCap p X = a • ((β_ X Y).hom ≫ ε_ X Y) := by
    have ep : p.iso.hom.app X = a • (drinfeldIso X).hom := by
      change a • 𝟙 X = p.iso.hom.app X ≫ (drinfeldIso X).inv at ha
      simpa only [Linear.smul_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id] using (congrArg (· ≫ (drinfeldIso X).hom) ha).symm
    rw [pivotalCap, ep, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    exact congrArg (a • ·) (drinfeldIso_evaluation X)
  have hex := braiding_tensor_right_hom_assoc X X Y ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom)
  simp only [Iso.inv_hom_id_assoc] at hex
  calc
    _ = a • 𝟙 X := ha.symm
    _ = pivotalPartialRight p (β_ X X).hom := by
      rw [pivotalPartialRight, e, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
      simp only [Linear.comp_smul]
      rw [whiskerLeft_comp, Category.assoc (X ◁ (β_ X Y).hom), ← hex,
        braiding_naturality_right_assoc, braiding_tensorUnit_right,
        ExactPairing.evaluation_coevaluation_assoc]
      simp
    _ = (pivotalDimension k p X * b) • 𝟙 X := by
      have free := pivotalPartialRight_free k p (𝟙 X) X
      rw [id_whiskerRight] at free
      rw [mul_comm, mul_smul, hc, ← free]
      simp only [pivotalPartialRight, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul]

/-- Closing the self-crossing of a simple object of pivotal dimension one
identifies its scalar with the canonical twist `θ_X`. -/
theorem pivotalTwist_of_self_braiding (p : PivotalStructure C) (X : C) [Simple X]
    (hd : pivotalDimension k p X = 1) (b : k) (hc : (β_ X X).hom = b • 𝟙 _) :
    (pivotalBraidingTwist p).θ.hom.app X = b • 𝟙 X := by
  rw [pivotalTwist_eq_dimension_mul_self k p X b hc, hd, one_mul]

end FusionCenter

namespace AbelianThreeCocycle
variable {G : Type} [CommGroup G] [Fintype G] (v : cocycles G ℂˣ)

/-- The graded model with its braiding parameter retained in the type. -/
def RibbonModel := Vec v

namespace RibbonModel

instance : Category (RibbonModel v) := inferInstanceAs (Category (Vec v))
instance : PointedFusionCategory ℂ (RibbonModel v) :=
  TwistedGradedVec.pointedFusionStructure _ _
instance : BraidedCategory (RibbonModel v) := GradedVec.twistedBraiding v.property

/-- The spherical normalization of the pointed model, with all simple dimensions one. -/
def pivot : PivotalStructure (RibbonModel v) := TwistedGradedVec.normalizedPivot v.property.pentagon

/-- The ribbon structure obtained by applying the Drinfeld comparison to this pivot. -/
def ribbon : RibbonStructure (RibbonModel v) :=
  ribbonOfSphericalPivot ℂ (pivot v) (TwistedGradedVec.normalizedPivot_spherical v.property.pentagon)

/-- The line supported in degree `a`. -/
abbrev line (a : G) : RibbonModel v := GradedVec.line ℂ a

/-- The degree labels identify the simple classes without repetition. -/
def labels : G ≃ SimpleClass (RibbonModel v) := TwistedGradedVec.degreeClasses v.property.pentagon

instance simple_line (a : G) : Simple (line v a) := GradedVec.simple_line ℂ a

/-- Tensoring lines multiplies the degrees. -/
def tensorLines (a b : G) : line v a ⊗ line v b ≅ line v (a*b) :=
  GradedVec.lineTensorIso ℂ a b

/-- The sole channel in `a ⊗ b` has degree `a*b` and multiplicity one. -/
theorem multiplicity [DecidableEq G] (a b c : G) :
    Module.finrank ℂ (line v c ⟶ line v a ⊗ line v b) = if a*b = c then 1 else 0 :=
  (Linear.homCongr ℂ (Iso.refl (line v c)) (tensorLines v a b)).finrank_eq.trans
    ((GradedVec.fromLineLinearEquiv (GradedVec.line ℂ (a*b)) c).finrank_eq.trans
      (GradedVec.line_finrank ℂ _ _))

/-- The dimension of every simple object is one. -/
theorem dimension (X : RibbonModel v) [h : Simple X] : ribbonTrace ℂ (ribbon v) X (𝟙 X) = 1 := by
  change quantumDimension ℂ (𝟙 X ≫ ((pivot v).iso.hom.app X ≫
    (drinfeldIso X).inv) ≫ (drinfeldIso X).hom) = _
  rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact @TwistedGradedVec.normalizedPivot_simple G ℂ _ _ _ _ _ v.property.pentagon X h

/-- The twist of the degree-`a` line has scalar `c(a,a)`. -/
theorem twist_line (a : G) :
    (ribbon v).θ.hom.app (line v a) = (v.val.2 a a : ℂ) • 𝟙 (line v a) := by
  refine pivotalTwist_of_self_braiding ℂ (pivot v) (line v a) ?_ _ ?_
  · exact @TwistedGradedVec.normalizedPivot_simple G ℂ _ _ _ _ _ v.property.pentagon
      (line v a) (simple_line v a)
  · exact self_line v a

open GradedVec in
/-- Monodromy on a pair of homogeneous lines has scalar `c(a,b)c(b,a)`. -/
theorem doubleBraiding_line (a b : G) :
    (doubleBraiding (line v a) (line v b)).hom =
      ((v.val.2 a b : ℂ) * v.val.2 b a) • 𝟙 _ := by
  apply tensorLine_hom_ext a b
  let A := (GradedVec.line ℂ a).obj
  let B := (GradedVec.line ℂ b).obj
  let t := pureTensor A B rfl (lineVector a) (lineVector b)
  change (crossing v.val.2 B A).app _ ((crossing v.val.2 A B).app _ t) =
    ((v.val.2 a b : ℂ) * v.val.2 b a) • t
  simp only [t, crossing_pure, map_smul, smul_smul]

/-- In degree order the categorical S-matrix equals the polarization of `a ↦ c(a,a)`. -/
theorem sMatrix_eq :
    ((ribbon v).sMatrix ℂ).submatrix (labels v) (labels v) =
      Matrix.of (Laws.preMetricForm v.property).pointedS := by
  ext a b
  have he : (ribbon v).sMatrix ℂ (labels v a) (labels v b) =
      ribbonTrace ℂ (ribbon v) _ (doubleBraiding (line v a) (line v b)).hom := by
    rw [RibbonStructure.sMatrix_apply ℂ]
    apply congrArg (TensorCategory.unitEndEquiv (C := RibbonModel v) (k := ℂ)).symm
    exact (ribbon v).trace_doubleBraiding_iso (SimpleClass.repOfIso (line v a))
      (SimpleClass.repOfIso (line v b))
  let : Simple (line v a ⊗ line v b) := Simple.of_iso (tensorLines v a b)
  rw [Matrix.submatrix_apply, he, doubleBraiding_line, map_smul, dimension, smul_eq_mul, mul_one]
  change _ = ((v.val.2 (a*b) (a*b) / (v.val.2 a a * v.val.2 b b) : ℂˣ) : ℂ)
  rw [diagonal_mul v.property, mul_div_cancel_left, Units.val_mul]

/-- Nondegeneracy of the diagonal quadratic form gives modularity. -/
theorem isModular (hm : (Laws.preMetricForm v.property).IsMetric) :
    (ribbon v).IsModular ℂ := by
  classical
  rw [(ribbon v).isModular_iff_det_submatrix_ne_zero ℂ (labels v), sMatrix_eq]
  exact hm.det_ne_zero

/-- The modular tensor category of the metric cocycle `v = (ω,c)`. -/
@[instance_reducible] def modular (hm : (Laws.preMetricForm v.property).IsMetric) :
    ModularTensorCategory ℂ (RibbonModel v) := by
  letI := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  letI := PremodularCategory.ofRibbon ℂ (ribbon v)
  exact ModularFusionCategory.ofModular ℂ (isModular v hm)

end RibbonModel
end AbelianThreeCocycle
end CatLib
