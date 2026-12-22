/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:21:14 +08:00
-/
module

public import CatLib.FusionCategory.Center.MultiplicityFree
public import CatLib.FusionCategory.Center.TransferAverage

/-! # Detecting a commutator by transfer on a repeated constituent -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open GrothendieckRing FusionCenter FusionCenter.Restriction CharacterProjector Finset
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
attribute [local instance] fusionCategory_center FusionCategory.center BraidedFusionCategory.ofExisting

theorem post_transfer (a : GrothendieckRing C) (Z : Center C) (s : Z ⟶ U) :
    transferRepresentation p Z a s = s ≫ transferRepresentation p U a (𝟙 U) := by
  rw [← (simpleBasis (C := C) ℂ).sum_repr a]
  simp only [simpleBasis_apply,map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,
    transferRepresentation_of,Category.id_comp,Preadditive.comp_sum,Preadditive.comp_zsmul]

include p in
theorem detected (a : GrothendieckRing C) (h : a ≠ 0) :
    ∃ (b : SimpleClass (Center C)) (s : b.rep ⟶ U), transferRepresentation p b.rep a s ≠ 0 := by
  by_contra! hn
  apply h
  have z : transferRepresentation p U a (𝟙 U) = 0 := by
    apply Semisimple.map_ext_simple (𝟭 (Center C)) (IsMultifusionCategory.semisimple (k := ℂ) _)
    intro i s
    change s ≫ transferRepresentation p U a (𝟙 U) = s ≫ 0
    rw [← post_transfer,hn,comp_zero]
  apply faithful_transfer p
  rw [map_zero]
  apply LinearMap.ext
  intro s
  rw [post_transfer,z,comp_zero,LinearMap.zero_apply]

theorem commutator_detected (a b : GrothendieckRing C) (ne : a*b ≠ b*a) :
    ∃ (i : SimpleClass (Center C)) (s : i.rep ⟶ U),
      1 < vacuum i ∧ transferRepresentation p i.rep (a*b-b*a) s ≠ 0 := by
  obtain ⟨i,s,nz⟩ := detected p _ (sub_ne_zero.mpr ne)
  refine ⟨i,s,?_,nz⟩
  rw [← vacuum_induction]
  by_contra! le
  have ns : s ≠ 0 := fun z => nz (by rw [z,map_zero])
  have one := le.antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s,ns⟩)
  have line := (finrank_eq_one_iff_of_nonzero' s ns).mp one
  obtain ⟨c,hc⟩ := line (transferRepresentation p i.rep a s)
  obtain ⟨d,hd⟩ := line (transferRepresentation p i.rep b s)
  apply nz
  rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    ← hc,← hd,map_smul,map_smul,← hc,← hd,smul_comm,sub_self]

variable [Fintype (SimpleClass (Center C))]

theorem commutator_average (hs : p.IsSpherical) (a b : GrothendieckRing C) (ne : a*b ≠ b*a)
    (m : ℤ) (eq : averageUnit * (a*b-b*a) = m • (a*b-b*a)) :
    ∃ i : SimpleClass (Center C), 1 < vacuum i ∧
      (m : ℂ) * pivotalDimension ℂ p i.rep.1 = (vacuum i : ℂ) * G := by
  obtain ⟨i,s,v,nz⟩ := commutator_detected p a b ne
  refine ⟨i,v,?_⟩
  let r := ribbonCenterOfSpherical ℂ p hs
  have t := transfer_average p hs r (centerBraidingTwist_induced p) i
    (transferRepresentation p i.rep (a*b-b*a) s)
  rw [← Module.End.mul_apply,← map_mul,eq,map_zsmul,LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul ℂ,← mul_smul,mul_comm] at t
  exact smul_left_injective ℂ nz t

end CatLib.InducedUnit
