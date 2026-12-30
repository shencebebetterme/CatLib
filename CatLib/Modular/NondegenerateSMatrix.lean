/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:51:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.FusionCategory.Center.NondegenerateFusion
public import CatLib.FusionCategory.Center.TransferIndependence
public import CatLib.TensorCategory.Ribbon.SMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The S-matrix of a nondegenerate ribbon fusion category

A linear relation among Hopf columns gives a loop operator that vanishes on
all positive central simples. A reverse lift centralizes every positive
color, so the same operator vanishes on every paired lift. These exhaust the
central simples. Evaluating at the induced unit separates the coefficients.
This proof of the Müger criterion uses no ordering of the ground field.
See EGNO, §§8.19–8.20.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory CategoryTheory.Limits
open scoped Classical
namespace CatLib
open FusionCenter
attribute [local instance] FusionCenter.centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- A strand centralizing the loop color passes unchanged through a monodromy loop. -/
theorem pivotalLoop_whiskerLeft {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [BraidedCategory C] (p : PivotalStructure C) (G F V : C) (h : Centralizes G V) :
    pivotalPartialRight p (doubleBraiding (G ⊗ F) V).hom =
      G ◁ pivotalPartialRight p (doubleBraiding F V).hom := by
  rw [← pivotalPartialRight_whiskerLeft]
  congr 1
  simp [doubleBraiding, (centralizes_iff_braiding G V).mp h]

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (r : RibbonStructure C)

/-- The open Hopf link on a simple is the S entry divided by its ribbon dimension. -/
theorem RibbonStructure.partialMonodromy_simple (i j : SimpleClass C) :
    pivotalPartialRight r.toBraidingTwist.toPivotal (doubleBraiding i.rep j.rep).hom =
      (r.sMatrix k i j / pivotalDimension k r.toBraidingTwist.toPivotal i.rep) • 𝟙 i.rep := by
  let p := r.toBraidingTwist.toPivotal
  let m := (doubleBraiding i.rep j.rep).hom
  obtain ⟨s, hs⟩ := endomorphism_simple_eq_smul_id k (pivotalPartialRight p m)
  have tr : r.sMatrix k i j = ribbonTrace k r i.rep (pivotalPartialRight p m) := by
    rw [r.sMatrix_apply k]
    exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (trace_partial_right p m)
  rw [← hs, map_smul, smul_eq_mul, ribbonTrace_id_eq_pivotalDimension] at tr
  have nz : pivotalDimension k r.toPivotal i.rep ≠ 0 := simple_quantumDimension_ne_zero k (X := i.rep) (p.iso.app i.rep)
  rw [tr, mul_div_cancel_right₀ _ nz]
  exact hs.symm

section Criterion
variable (nd : IsMugerNondegenerate C)

include nd in
/-- Triviality of the Müger center implies nonsingularity of the categorical
S-matrix when the Drinfeld center is fusion, in any characteristic. -/
theorem RibbonStructure.isModular_of_centerFusion [IsFusionCategory k (Center C)] :
    r.IsModular k := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let F := Center.ofBraided C
  let G := reverseBraided (A := C)
  let d (i : SimpleClass C) := pivotalDimension k p i.rep
  apply (r.isModular_iff_det_ne_zero k).mpr
  intro singular
  obtain ⟨a, nz, ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let θ : 𝟭 (Center C) ⟶ 𝟭 (Center C) := {
    app Z := ∑ j, a j • monodromyLoop p Z (F.obj j.rep)
    naturality := fun X Y f => by
      change f ≫ _ = _ ≫ f
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
      exact Finset.sum_congr rfl fun j _ => congrArg (a j • ·) ((monodromyLoopNat p (F.obj j.rep)).naturality f) }
  have vanishes (i l : SimpleClass C) : θ.app (G.obj l.rep ⊗ F.obj i.rep) = 0 := by
    have loop (j : SimpleClass C) : monodromyLoop p (G.obj l.rep ⊗ F.obj i.rep) (F.obj j.rep) =
        (r.sMatrix k i j / d i) • 𝟙 _ := by
      have cross : Centralizes (G.obj l.rep) (F.obj j.rep) := by
        apply Center.ext
        change (β_ j.rep l.rep).inv ≫ (β_ j.rep l.rep).hom = 𝟙 _
        simp
      change pivotalPartialRight (centerPivotal p) (doubleBraiding _ _).hom = _
      rw [pivotalLoop_whiskerLeft _ _ _ _ cross]
      apply Center.ext
      change l.rep ◁ (monodromyLoop p (F.obj i.rep) (F.obj j.rep)).f = _
      rw [monodromyLoop_underlying]
      change l.rep ◁ pivotalPartialRight p (doubleBraiding i.rep j.rep).hom = _
      rw [r.partialMonodromy_simple k, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
      rfl
    have row : (∑ j, r.sMatrix k i j * a j) = 0 := congrFun ker i
    have sum : (∑ j, a j * (r.sMatrix k i j / d i)) = 0 := by
      simp_rw [← mul_div_assoc, mul_comm (a _)]; rw [← Finset.sum_div, row, zero_div]
    change (∑ j, a j • monodromyLoop p (G.obj l.rep ⊗ F.obj i.rep) (F.obj j.rep)) = 0
    simp_rw [loop, smul_smul]
    rw [← Finset.sum_smul, sum, zero_smul]
  have all : θ = 0 := by
    apply (natTransSimpleEquiv k _ _).injective
    funext b
    change θ.app b.rep = 0
    obtain ⟨⟨i,l⟩,rfl⟩ := (Nondegenerate.braidedPairEquiv k nd).surjective b
    let e := Nondegenerate.braidedPairLabelRepIso (K := k) nd i l ≪≫ β_ (F.obj i.rep) (G.obj l.rep)
    have natural := θ.naturality e.hom
    apply (cancel_mono e.hom).mp
    exact natural.symm.trans (by rw [vanishes]; simp)
  let U := centralInductionObj k (𝟙_ C)
  let f := endCounit k (𝟙_ C)
  have eval := congrArg (fun t : 𝟭 (Center C) ⟶ 𝟭 (Center C) =>
    (Center.forget C).map (t.app U) ≫ f) all
  change (Center.forget C).map (∑ j, a j • monodromyLoop p U (F.obj j.rep)) ≫ f = _ at eval
  simp only [Functor.map_sum, Functor.map_smul, Preadditive.sum_comp, Linear.smul_comp,
    NatTrans.app_zero, Functor.map_zero, zero_comp] at eval
  have sep := Fintype.linearIndependent_iff.mp (linearIndependent_transferFunctional k p)
  apply nz
  funext j
  apply sep a _ j
  have action (b : SimpleClass C) : (Center.forget C).map (monodromyLoop p U (F.obj b.rep)) ≫ f =
      transfer p b.rep U f := monodromyLoop_comp_functional p U (F.obj b.rep) f
  simpa only [action] using eval

/-- No characteristic restriction is needed for a nondegenerate category. -/
theorem RibbonStructure.isModular_of_isMugerNondegenerate
    (nd : IsMugerNondegenerate C) : r.IsModular k := by
  let := fusionCategory_center_of_nondegenerate k nd
  exact r.isModular_of_centerFusion k nd

end Criterion

/-- Müger's S-matrix criterion in all object and morphism universes. -/
theorem RibbonStructure.isModular_iff_trivialMuger :
    r.IsModular k ↔ IsMugerNondegenerate C :=
  ⟨r.isMugerNondegenerate_of_isModular k, r.isModular_of_isMugerNondegenerate k⟩

end CatLib
