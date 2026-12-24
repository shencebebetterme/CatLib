/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:35:12 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.OrdinaryCentralizer
public import CatLib.FusionCategory.Grading.EvenSimple
public import CatLib.Modular.PositiveTwist

/-! # Tannakian centralizer criterion for weak integrality -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
private theorem tannakian_row {A : Type*} [Category* A] [BraidedFusionCategory ℂ A]
    [Fintype (SimpleClass A)] (r : RibbonStructure A) (b : SimpleClass A)
    (S : ClosedSimpleClasses ℂ A)
    (gen : ∀ E : ClosedSimpleClasses ℂ A, S ≤ E ↔ E.mem b)
    (cent : Centralizes b.rep b.rep) (t : twistScalar ℂ r b = 1)
    (dim : ∃ m : ℕ, ribbonTrace ℂ r b.rep (𝟙 _) = m) : S.Tannakian := by
  obtain ⟨m,hm⟩ := dim
  have cl := scalar_twist_closure r b.rep (b.repᘁ : A) (twistScalar_smul_id ℂ r b).symm
  rw [t,one_smul,hm] at cl
  have d : drinfeldDimension ℂ b.rep = m := by
    let : Simple (𝟙_ A) := FusionCategory.simpleUnit ℂ
    apply smul_left_injective ℂ (id_nonzero (𝟙_ A))
    change drinfeldDimension ℂ b.rep • 𝟙 (𝟙_ A) = (m:ℂ) • 𝟙 (𝟙_ A)
    rw [← drinfeldDimension_closure ℂ (inferInstance : ExactPairing b.rep (b.repᘁ : A))]
    exact cl
  obtain ⟨E,tan,inc⟩ := ClosedSimpleClasses.exists_tannakian_of_self (k:=ℂ) b cent ⟨m,d⟩
  exact tan.of_le ((gen E).mpr inc)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "D" => fusionFPDim ℂ ρ.rep
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "B" => fusionBasedRingData (C:=C) ℂ
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
include h

open ModularDimension
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 180000

variable [Fintype (SimpleClass (Center C))] {U : ClosedSimpleClasses ℂ C}
    (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => U.tensorPreimage (Center.forget C)
include mem

/-- The symmetric centralizer is automatically Tannakian. The generator
has trivial twist since it occurs in induction of the unit. -/
theorem weak_iff_tannakian_centralizer :
    IsWeaklyIntegralFusion (C:=C) ℂ ↔ (T).centralizer.Tannakian := by
  refine ⟨fun weak => ?_,fun tan => (h.weak_iff_ordinary_centralizer mem).mpr
    (tan.1.trans ((T).doubleCentralizer_of_ambient_nondegenerate
      (isMugerNondegenerate_center ℂ)).le)⟩
  obtain ⟨s,hs,dim,b,⟨line,zero,_⟩,_⟩ := h.weak_negative_summand weak
  obtain ⟨cent,gen⟩ := h.negative_generator s mem hs (dim ρ) b line
  let r := ribbonCenterOfSpherical ℂ s hs
  have t := twist_fixed s r (centerBraidingTwist_induced s) b
  rw [line.one,Nat.cast_one,mul_one] at t
  refine tannakian_row r b (T).centralizer gen ?_ t ?_
  · exact (cent b).mpr zero
  refine ⟨(ordinaryMass ρ b.rep.1).toNat,?_⟩
  rw [centerDimension_eq_pivotalDimension s r (centerBraidingTwist_induced s),
    Spectrum.Column.decomp h s b]
  simp only [zero,Nat.cast_zero,Int.cast_zero,zero_mul,add_zero]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Spectrum.Column.ordinary_nonneg (ρ:=ρ) b)]

end CatLib.IsNearIntegralAt
