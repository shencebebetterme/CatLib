/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:36:31 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferLines
public import CatLib.FusionCategory.Center.CommutatorTransfer
public import CatLib.FusionCategory.Center.MultiplicityTrace
public import CatLib.FusionCategory.Center.InductionMarkovTrace

/-! # Recovering Grothendieck coordinates from simple multiplicity spaces -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "K" => GrothendieckRing C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
variable (p : PivotalStructure C)
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting

theorem central_scalar (a : K) (ha : ∀ i : I, of i.rep * a = a * of i.rep)
    (b : L) (s : b.rep ⟶ U) (t : U ⟶ b.rep) (st : s ≫ t = 𝟙 b.rep) :
    ∃ c : ℂ, ∀ f : b.rep ⟶ U, transferRepresentation p b.rep a f = c • f := by
  let T := transferRepresentation p U a (𝟙 U)
  have eq (i : I) : T ≫ transferEnd ℂ p i.rep = transferEnd ℂ p i.rep ≫ T := by
    have e := congrArg (fun y => transferRepresentation p U y (𝟙 U)) (ha i)
    simp only [map_mul,Module.End.mul_apply,transferRepresentation_of,Category.id_comp] at e
    exact e.trans (post_transfer p a U _)
  have comm (u : U ⟶ U) : T ≫ u = u ≫ T := by
    rw [← (transferBasis p).sum_repr u]
    simp only [Preadditive.comp_sum,Preadditive.sum_comp,Linear.comp_smul,Linear.smul_comp,
      transferBasis_apply,eq]
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (s ≫ T ≫ t)
  refine ⟨c,fun f => ?_⟩
  rw [post_transfer]
  change f ≫ T = _
  calc
    _ = s ≫ (t ≫ f) ≫ T := by rw [← Category.assoc,← Category.assoc,st,Category.id_comp]
    _ = _ := by rw [← comm,← Category.assoc T,← Category.assoc s,← hc,Linear.smul_comp,Category.id_comp]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

theorem paired_coordinate (hs : p.IsSpherical) (a : K) (i : I) :
    underlyingPivotalTrace ℂ p U
      (transferRepresentation p U a (𝟙 U) ≫ transferEnd ℂ p (fusionDualClass ℂ i).rep) =
      ((simpleBasis ℂ).repr a i : ℂ) * G := by
  have pair (j : I) : underlyingPivotalTrace ℂ p U
      (transferEnd ℂ p j.rep ≫ transferEnd ℂ p (fusionDualClass ℂ i).rep) =
      if i = j then G else 0 := by
    rw [transferPairing,(fusionDualClass_involutive ℂ).injective.eq_iff]
    exact if_congr Iff.rfl (induction_unit_sum_sq p hs) rfl
  conv_lhs => rw [← (simpleBasis ℂ).sum_repr a]
  simp only [simpleBasis_apply,map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,
    transferRepresentation_of,Category.id_comp,Preadditive.sum_comp,Preadditive.zsmul_comp,
    pair]
  simp only [zsmul_eq_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

variable [Fintype (SimpleClass (Center C))]

theorem trace_by_support (hs : p.IsSpherical) (T : U ⟶ U) :
    underlyingPivotalTrace ℂ p U T =
      ∑ b ∈ inducedUnitSupport (C:=C), pivotalDimension ℂ p b.rep.1 *
        LinearMap.trace ℂ (b.rep ⟶ U) (Linear.rightComp ℂ b.rep T) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  refine (InductionTrace.ribbonTrace_eq_underlying p r ht T).symm.trans ?_
  rw [ribbonTrace_eq_sum_multiplicity_trace]
  simp_rw [centerDimension_eq_pivotalDimension p r ht]
  symm
  apply sum_subset (subset_univ _)
  intro b _ h
  have z : Module.finrank ℂ (b.rep ⟶ U) = 0 :=
    by_contra fun n => h (mem_filter.mpr ⟨mem_univ _,n⟩)
  have := Module.finrank_zero_iff.mp z
  rw [Subsingleton.elim (Linear.rightComp ℂ b.rep T) 0,map_zero,mul_zero]

/-- The contribution of b after subtracting the scalar c. Taking c to be
the eigenvalue on a repeated summand removes its entire matrix block. -/
def residual (a : K) (c : ℂ) (i : I) (b : L) : ℂ :=
  pivotalDimension ℂ p b.rep.1 * LinearMap.trace ℂ (b.rep ⟶ U)
    (Linear.rightComp ℂ b.rep
      ((transferRepresentation p U a (𝟙 U) - c • 𝟙 U) ≫
        transferEnd ℂ p (fusionDualClass ℂ i).rep))

theorem residual_sum (hs : p.IsSpherical) (a : K) (c : ℂ) (i : I) :
    (↑((simpleBasis ℂ).repr a i) - c * ((simpleBasis ℂ).repr 1 i : ℂ)) * G =
      ∑ b ∈ inducedUnitSupport, residual p a c i b := by
  unfold residual
  rw [← trace_by_support p hs,Preadditive.sub_comp,Linear.smul_comp,map_sub,map_smul,
    smul_eq_mul,paired_coordinate p hs]
  have e := paired_coordinate p hs 1 i
  rw [map_one,Module.End.one_apply] at e
  rw [e]; ring

omit [Fintype (SimpleClass (Center C))] in
theorem residual_zero (a : K) (c : ℂ) (i : I) (b : L)
    (e : ∀ s : b.rep ⟶ U, transferRepresentation p b.rep a s = c • s) :
    residual p a c i b = 0 := by
  have z : Linear.rightComp ℂ b.rep
      ((transferRepresentation p U a (𝟙 U) - c • 𝟙 U) ≫
        transferEnd ℂ p (fusionDualClass ℂ i).rep) = 0 := by
    apply LinearMap.ext
    intro s
    change s ≫ _ = 0
    rw [← Category.assoc,Preadditive.comp_sub,← post_transfer,e,Linear.comp_smul,
      Category.comp_id,sub_self,zero_comp]
  rw [residual,z,map_zero,mul_zero]

omit [Fintype (SimpleClass (Center C))] in
theorem Line.residual {b : L} {χ : K →+* ℂ} (l : Line p b χ)
    (a : K) (c : ℂ) (i : I) :
    InducedUnit.residual p a c i b =
      pivotalDimension ℂ p b.rep.1 * ((χ a - c) * χ (of (fusionDualClass ℂ i).rep)) := by
  have z : Linear.rightComp ℂ b.rep
      ((transferRepresentation p U a (𝟙 U) - c • 𝟙 U) ≫
        transferEnd ℂ p (fusionDualClass ℂ i).rep) =
        ((χ a - c) * χ (of (fusionDualClass ℂ i).rep)) • LinearMap.id := by
    apply LinearMap.ext
    intro s
    change s ≫ _ = ((χ a - c) * χ (of (fusionDualClass ℂ i).rep)) • s
    rw [← Category.assoc,Preadditive.comp_sub,← post_transfer,l.act,Linear.comp_smul,
      Category.comp_id,← sub_smul,Linear.smul_comp,← transferRepresentation_of,l.act,smul_smul]
  rw [InducedUnit.residual,z,map_smul,LinearMap.trace_id,vacuum_induction,l.one,
    Nat.cast_one,smul_eq_mul,mul_one]

end CatLib.InducedUnit
