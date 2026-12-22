/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:49:38 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.Kernel
public import CatLib.GroupTheory.MetricNormPlane
public import CatLib.GroupTheory.AbelianTraceSurjective
public import CatLib.Models.GradedVec.Twist.PointedRibbon

/-! # Explicit primary representatives for the pointed kernel -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false


open AbelianThreeCocycle

variable {G : Type} [CommGroup G] [Fintype G] (v : cocycles G ℂˣ)

local notation "R" => RibbonModel.ribbon v
local notation "C" => RibbonModel v

private abbrev braided (w : cocycles G ℂˣ) : BraidedFusionCategory ℂ (RibbonModel w) :=
  BraidedFusionCategory.ofExisting ℂ (RibbonModel w)
attribute [local instance] braided

theorem twist (i : G) : twistScalar ℂ (R) (RibbonModel.labels v i) = (v.val.2 i i : ℂ) := by
  let j := RibbonModel.labels v i
  let e : j.rep ≅ RibbonModel.line v i := SimpleClass.repOfIso _
  have a := (R).θ.hom.naturality e.hom
  change e.hom ≫ (R).θ.hom.app (RibbonModel.line v i) = (R).θ.hom.app j.rep ≫ e.hom at a
  rw [RibbonModel.twist_line v i,← twistScalar_smul_id ℂ (R) j,Linear.comp_smul,Linear.smul_comp] at a
  erw [Category.id_comp,Category.comp_id] at a
  exact smul_left_injective ℂ ((isIso_iff_nonzero e.hom).mp (by infer_instance)) a.symm

theorem realize (hm : (Laws.preMetricForm v.property).IsMetric)
    {p : ℕ} (card : Fintype.card G = p^2)
    (s : ∑ i, (v.val.2 i i : ℂ) = -(p:ℂ)) :
    ∃ x : unitary, Presents x.val (p^2) ∧ phase x = -1 := by
  let := Fintype.ofEquiv G (RibbonModel.labels v)
  have nd := (R).isModular_iff_isMugerNondegenerate.mp (RibbonModel.isModular v hm)
  let X := ofCategory ℂ (C) nd
  have pt : IsPointedTensorCategory («C»:=C) := PointedTensorCategory.pointed (k:=ℂ) inferInstance
  have d : fusionGlobalFPDim («C»:=C) ℂ = ((p^2 : ℕ) : ℝ) := by
    rw [(pointed_iff_globalFPDim_eq_rank ℂ).mp pt,← Fintype.card_congr (RibbonModel.labels v),card]
  have h : Presents (classOf X) (p^2) := ⟨X,rfl,pt,d⟩
  let x : unitary := ⟨classOf X,h.pseudo⟩
  have hr : PositiveRibbon (R) := by
    apply (positiveRibbon_iff _).mpr
    intro i
    refine ⟨1,one_pos,?_⟩
    rw [Complex.ofReal_one,← ribbonTrace_id_eq_ribbonSimpleDimension]
    exact RibbonModel.dimension v i.rep
  have t : ∑ i : SimpleClass (C), twistScalar ℂ (R) i = p * phase x := by
    rw [phase,charge_eq (X:=X) hr rfl]
    exact gauss (X:=X) pt hr (d.trans (Nat.cast_pow ..))
  rw [← Equiv.sum_comp (RibbonModel.labels v),show
    (∑ i, twistScalar ℂ (R) (RibbonModel.labels v i)) = -(p:ℂ) by simp_rw [twist,s]] at t
  have nz : p ≠ 0 := fun e => by have w := h.pos; simp [e] at w
  refine ⟨x,h,mul_left_cancel₀ (Nat.cast_ne_zero.mpr nz : (p:ℂ) ≠ 0) ?_⟩
  rw [← t,mul_neg_one]

/-- The plane with form exp(2πi Norm(x)/p) gives the required
representative in dimension p², including in characteristic two. -/
theorem plane (p : ℕ) (hp : p.Prime) :
    ∃ x : unitary, Presents x.val (p^2) ∧ phase x = -1 := by
  let := Fact.mk hp
  let H := Multiplicative (GaloisField p 2)
  let := Fintype.ofFinite H
  let q := MetricNormPlane.form p
  let Q : quadraticForms H ℂˣ := ⟨q.q,q.inv,q.polar_mul⟩
  obtain ⟨w,e⟩ := exists_cocycle Q
  have eq : (Laws.preMetricForm w.property).q = q.q := funext e
  apply realize w
  · intro x h
    rw [eq] at h
    exact MetricNormPlane.metric p x h
  · rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Multiplicative.toAdd : H ≃ GaloisField p 2)).trans
      (GaloisField.card p 2 (by decide))
  · simp_rw [e]
    exact MetricNormPlane.sum_form p

end CatLib.Signature.Pointed
