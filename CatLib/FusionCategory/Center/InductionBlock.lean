/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:11:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedUnitAlgebra
public import CatLib.FusionCategory.Center.InductionMarkovTraceAll
public import CatLib.FusionCategory.Center.CharacterProjector

/-! # Traces on individual summands of the induced unit

The trace of any central endomorphism compressed to i ⊗ 1 ⊗ i*
is proportional to its full trace, with weight dim(i)² / dim(C).
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
variable (p : PivotalStructure C)
set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

def diagonalTrace (i : I) : (U ⟶ U) →ₗ[ℂ] ℂ :=
  (pivotalScalarTrace ℂ p ((W) i)).comp <|
    (Linear.leftComp ℂ ((W) i) (biproduct.ι (W) i)).comp <|
      (Linear.rightComp ℂ U.1 (biproduct.π (W) i)).comp
        ((Center.forget C).mapLinearMap ℂ)

theorem diagonalTrace_id (hs : p.IsSpherical) (i : I) :
    diagonalTrace p i (𝟙 U) = pivotalDimension ℂ p i.rep ^ 2 := by
  change quantumDimension ℂ ((biproduct.ι (W) i ≫ 𝟙 _ ≫ biproduct.π (W) i) ≫ _) = _
  rw [Category.id_comp,biproduct.ι_π_self,Category.id_comp]
  change pivotalDimension ℂ p ((W) i) = _
  rw [pivotalDimension_tensor,pivotalDimension_tensor,pivotalDimension_unit_over,mul_one,pow_two]
  exact congrArg (_ * ·) (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs i.rep).symm)

theorem diagonalTrace_mul (hs : p.IsSpherical) (i : I) (t : U ⟶ U) :
    diagonalTrace p i t * G =
      pivotalDimension ℂ p i.rep ^ 2 * underlyingPivotalTrace ℂ p U t := by
  have gen (j : I) : diagonalTrace p i (transferBasis p j) * G =
      pivotalDimension ℂ p i.rep ^ 2 * underlyingPivotalTrace ℂ p U (transferBasis p j) := by
    rw [transferBasis_apply]
    by_cases e : j = fusionUnitClass ℂ
    · subst j
      rw [transferEnd_unit_rep,diagonalTrace_id p hs]
      change _ = _ * quantumDimension ℂ (𝟙 _ ≫ p.iso.hom.app (inductionEnd (𝟙_ C)))
      rw [Category.id_comp]
      exact congrArg (_ * ·) (induction_unit_sum_sq p hs).symm
    · have d : diagonalTrace p i (transferEnd ℂ p j.rep) = 0 :=
        (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
          (transfer_block_trace_nonunit ℂ p j e i)).trans (map_zero _)
      have z : underlyingPivotalTrace ℂ p U (transferEnd ℂ p j.rep) = 0 :=
        transferEnd_trace_nonunit ℂ p j e
      rw [d,z,zero_mul,mul_zero]
  rw [← (transferBasis p).sum_repr t,map_sum,map_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,gen,mul_left_comm]

theorem diagonalTrace_retract (hs : p.IsSpherical) (i : I) {B : Center C}
    (s : B ⟶ U) (r : U ⟶ B) (sr : s ≫ r = 𝟙 B) :
    diagonalTrace p i (r ≫ s) * G = pivotalDimension ℂ p i.rep ^ 2 *
      pivotalDimension ℂ p B.1 := by
  rw [diagonalTrace_mul p hs]
  have e : s.f ≫ r.f = 𝟙 B.1 := congrArg (fun t : B ⟶ B => t.f) sr
  congr 1
  change pivotalScalarTrace ℂ p U.1 (r.f ≫ s.f) = _
  rw [pivotalScalarTrace_cyclic,e]
  change quantumDimension ℂ (𝟙 _ ≫ p.iso.hom.app B.1) = _
  rw [Category.id_comp]
  rfl

end CatLib.InducedUnit
