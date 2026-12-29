/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:20:57 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.TensorCategory.Ribbon.BalancedScalar
public import CatLib.TensorCategory.RibbonEquivalence

/-! # Scalar conjugation of ribbon data

Restrict scalars along the inverse automorphism. This keeps the category,
tensor product, duals, braiding and twist as they are. The numerical
entries of both modular matrices change by the original automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Reinterpret an equation of morphisms after scalar conjugation. -/
theorem conjugate_smul (σ : k ≃+* k) (a : k) {X Y : C} (f : X ⟶ Y) :
    let b := a • f
    letI := FusionCategory.conjugate (C := C) σ
    σ a • f = b := by
  change σ.symm (σ a) • f = a • f
  rw [σ.symm_apply_apply]

/-- The numbered fusion table is unchanged. -/
theorem conjugate_categoryTable (σ : k ≃+* k) {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    let t := categoryTable k e
    letI := FusionCategory.conjugate (C := C) σ
    categoryTable k e = t :=
  funext fun i => funext fun j => funext fun l =>
    conjugate_fusionMultiplicity σ (e i).rep (e j).rep (e l).rep

/-- The intrinsic dimension changes by the field automorphism, without
any choice of pivotal structure. -/
theorem conjugate_globalDim [IsAlgClosed k] (σ : k ≃+* k) :
    let a := TensorCategory.globalDim k C
    letI := FusionCategory.conjugate (C := C) σ
    TensorCategory.globalDim k C = σ a := by
  let e := simpleDoubleDualIso (C := C) k
  have t := (conjugate_categoricalDim σ e).trans (congrArg σ (FusionCategory.intrinsicDim_eq k C e).symm)
  let := FusionCategory.conjugate (C := C) σ
  exact (FusionCategory.intrinsicDim_eq k C e).trans t

variable [BraidedCategory C] (S : RibbonStructure C) (σ : k ≃+* k)

/-- A balancing need not be ribbon to have conjugate twist eigenvalues. -/
theorem conjugate_balancedTwistScalar [IsAlgClosed k] (t : BraidingTwist C) (i : SimpleClass C) :
    let a := balancedTwistScalar k t i
    letI := FusionCategory.conjugate (C := C) σ
    balancedTwistScalar k t i = σ a := by
  have h := (conjugate_smul σ (balancedTwistScalar k t i) (𝟙 i.rep)).trans
    (balancedTwistScalar_smul_id k t i)
  let := FusionCategory.conjugate (C := C) σ
  exact smul_left_injective k (id_nonzero i.rep) ((balancedTwistScalar_smul_id k t i).trans h.symm)

theorem conjugate_twistScalar [IsAlgClosed k] (i : SimpleClass C) :
    let a := twistScalar k S i
    letI := FusionCategory.conjugate (C := C) σ
    twistScalar k S i = σ a :=
  conjugate_balancedTwistScalar σ S.toBraidingTwist i

theorem conjugate_ribbonSimpleDimension (i : SimpleClass C) :
    let a := ribbonSimpleDimensionOver k S i
    letI := FusionCategory.conjugate (C := C) σ
    ribbonSimpleDimensionOver k S i = σ a := by
  have u := conjugate_unit_scalar (C := C) σ (S.trace (𝟙 i.rep))
  have w := ribbonTrace_id_eq_ribbonSimpleDimensionOver k S i
  let := FusionCategory.conjugate (C := C) σ
  exact (ribbonTrace_id_eq_ribbonSimpleDimensionOver k S i).symm.trans (u.trans (congrArg σ w))

theorem conjugate_sMatrix (i j : SimpleClass C) :
    let a := S.sMatrix k i j
    letI := FusionCategory.conjugate (C := C) σ
    S.sMatrix k i j = σ a := by
  have h := conjugate_unit_scalar (C := C) σ (S.trace (doubleBraiding i.rep j.rep).hom)
  have t := h.trans (congrArg σ (S.sMatrix_apply k i j).symm)
  let := FusionCategory.conjugate (C := C) σ
  exact (S.sMatrix_apply k i j).trans t

/-- The Hopf-link determinant stays nonzero under conjugation. -/
theorem conjugate_isModular_iff :
    let m := S.IsModular k
    letI := FusionCategory.conjugate (C := C) σ
    S.IsModular k ↔ m := by
  classical
  let := SimpleClass.fintype k C
  let M := S.sMatrix k
  have a : S.IsModular k ↔ M.det ≠ 0 := S.isModular_iff_det_ne_zero k
  have b := conjugate_sMatrix S σ
  let := FusionCategory.conjugate (C := C) σ
  have e : S.sMatrix k = σ.toRingHom.mapMatrix M := Matrix.ext b
  exact (S.isModular_iff_det_ne_zero k).trans ((show (S.sMatrix k).det ≠ 0 ↔ M.det ≠ 0 by
    rw [e, ← RingHom.map_det]
    exact map_ne_zero_iff σ.toRingHom σ.injective).trans a.symm)

/-- Ribbon equivalence to the target with scalar action conjugated by `φ`.
Forming the relation with abstract categories fixes the linear structures
even for concrete categories with other available scalar instances. -/
def RibbonStructure.EquivalentAfterConjugation {D : Type*} [Category* D]
    [FusionCategory k D] [BraidedCategory D] (r : RibbonStructure C)
    (s : RibbonStructure D) (φ : k ≃+* k) : Prop :=
  letI := FusionCategory.conjugate (C := D) φ
  TensorCategory.IsRibbonEquivalent k r.θ s.θ

end CatLib
