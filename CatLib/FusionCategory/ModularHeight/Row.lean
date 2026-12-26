/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:02:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberPairing
public import CatLib.FusionCategory.Witt.CenterPositivityTrace
public import CatLib.FusionCategory.Center.Trace
public import CatLib.FusionCategory.Center.IdentityAut
public import CatLib.TensorCategory.Ribbon.SMatrix
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # Detecting trivial twists by an invertible row of the S-matrix

The Drinfeld trace of a multiplicative endomorphism of a connected étale
algebra vanishes unless the endomorphism is the identity. Separability
ensures that the identity has nonzero Drinfeld trace. This gives the row
test of Shen, *A hierarchy of fusion categories by pivotal height*, §§7–8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits FusionCenter TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Trace
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
include h

/-- The Drinfeld trace on a connected étale algebra never vanishes. -/
theorem IsConnectedEtaleAlgebraObject.drinfeldTrace_ne_zero :
    (leftQuantumTrace (drinfeldIso A).hom).asHom ≠ 0 := by
  open Frobenius.FiberPairing in
  obtain ⟨t, ht⟩ := exists_retraction k h
  let := h.1.1
  let := Frobenius.FiberPairing.perfect k h t ht
  let := FusionCategory.simpleUnit (C := C) k
  obtain ⟨a, ha, eq⟩ := Frobenius.FiberPairing.cup_mul k h t ht
  rw [← FrobeniusPairing.casimir_trace t]
  change Frobenius.FiberPairing.cup k h t ht ≫ μ[A] ≫ t ≠ 0
  rw [← Category.assoc, eq, Linear.smul_comp, ht]
  exact smul_ne_zero ha (id_nonzero _)

/-- Shen, Lemma 7.1. Multiplicativity alone suffices for the trace test. -/
theorem IsConnectedEtaleAlgebraObject.ribbonTrace_ne_zero_iff (r : RibbonStructure C)
    (u : A ⟶ A) (hu : μ[A] ≫ u = (u ⊗ₘ u) ≫ μ[A]) :
    ribbonTrace k r A u ≠ 0 ↔ u ≫ r.θ.hom.app A = 𝟙 A := by
  let := h.1.1
  let := RightModules.simple_regular_of_finrank_one k A
    (RightModules.semisimple_of_fusion k h.1.2 _) h.2
  change (TensorCategory.unitEndEquiv C k).symm
    (leftQuantumTrace (u ≫ r.θ.hom.app A ≫ (drinfeldIso A).hom)) ≠ 0 ↔ _
  rw [← Category.assoc, map_ne_zero_iff _ (AlgEquiv.injective _)]
  constructor
  · intro n
    apply FrobeniusPairing.eq_id_of_drinfeldTrace_ne_zero k
    · rw [← Category.assoc, hu, Category.assoc, r.toBraidingTwist.mul_hom,
        ← Category.assoc, tensorHom_comp_tensorHom]
    · exact fun e => n (End.ext e)
  · intro e
    rw [e, Category.id_comp]
    exact fun z => h.drinfeldTrace_ne_zero (congrArg End.asHom z)

end Trace

namespace ModularHeight
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] (r : RibbonStructure C)

/-- An invertible object supplies a simple row label. -/
def row (g : (Skeleton C)ˣ) : SimpleClass C :=
  letI := FusionCategory.simpleUnit (C := C) k
  letI := (invertibleRepresentative g).simple
  SimpleClass.of ((fromSkeleton C).obj g.val)

omit [IsAlgClosed k] in
theorem row_monodromy (g : (Skeleton C)ˣ) (Y : C) :
    (row k g).rep ◁ (monodromyHom C g).app Y =
      (doubleBraiding (row k g).rep Y).hom := by
  let := FusionCategory.simpleUnit (C := C) k
  let := (invertibleRepresentative g).simple
  let e : (row k g).rep ≅ (fromSkeleton C).obj g.val := SimpleClass.repOfIso _
  have eq : toSkeleton (row k g).rep = g.val :=
    (toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩).trans (toSkeleton_fromSkeleton_obj _)
  have hi : IsTensorInvertible (row k g).rep :=
    (isTensorInvertible_iff_isUnit _).mpr (eq.symm ▸ g.isUnit)
  have ei : ((isTensorInvertible_iff_isUnit _).mp hi).unit = g := Units.ext eq
  rw [← show monodromyHom C ((isTensorInvertible_iff_isUnit _).mp hi).unit =
    monodromyHom C g from congrArg _ ei, monodromyHom_apply hi, ofInvertible_spec]

variable [Fintype (SimpleClass C)]

/-- The product of an invertible S-row and the column of simple multiplicities. -/
def rowSum (A : C) (g : (Skeleton C)ˣ) : k :=
  ∑ i : SimpleClass C, r.sMatrix k (row k g) i * (Module.finrank k (i.rep ⟶ A) : k)

/-- The row sum is the character trace times the dimension of the row. -/
theorem rowSum_eq (A : C) (g : (Skeleton C)ˣ) :
    rowSum k r A g = ribbonTrace k r (row k g).rep (𝟙 _) *
      ribbonTrace k r A ((monodromyHom C g).app A) := by
  let χ := monodromyHom C g
  change _ = _ * ribbonTrace k r A (χ.val.asIso.hom.app A)
  rw [ribbonTrace_sum_simples, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [r.sMatrix_apply k]
  change ribbonTrace k r _ (doubleBraiding (row k g).rep i.rep).hom * _ =
    _ * (_ * ribbonTrace k r i.rep (χ.app i.rep))
  rw [← row_monodromy, simpleScalar_spec k,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ribbonTrace_id_eq_pivotalDimension, pivotalDimension_tensor,
    ribbonTrace_id_eq_pivotalDimension, ribbonTrace_id_eq_pivotalDimension]
  ring

/-- Shen, equation (8.2) and the S-row test, before minimizing the order. -/
theorem rowSum_ne_zero_iff {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (g : (Skeleton C)ˣ) :
    rowSum k r A g ≠ 0 ↔ (monodromyHom C g).app A ≫ r.θ.hom.app A = 𝟙 A := by
  have hn : ribbonTrace k r (row k g).rep (𝟙 _) ≠ 0 := by
    rw [ribbonTrace_id_eq_pivotalDimension]
    exact simple_quantumDimension_ne_zero k (X := (row k g).rep) (r.toBraidingTwist.toPivotal.iso.app (row k g).rep)
  rw [rowSum_eq, mul_ne_zero_iff, and_iff_right hn]
  apply h.ribbonTrace_ne_zero_iff
  rw [TensorIdentityAut.naturality, TensorIdentityAut.app_tensor]

end ModularHeight
end CatLib
