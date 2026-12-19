/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:54:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferPerron
public import CatLib.FusionCategory.NearIntegral.RepeatedTransfer

/-! # The action of the restricted induced unit on each multiplicity space -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "U" => centralInductionObj ℂ (𝟙_ C)
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting

variable [Fintype (SimpleClass (Center C))] (p : PivotalStructure C) (hs : p.IsSpherical)
  (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

include ht in
omit [Fintype (SimpleClass (Center C))] in
theorem transfer_simple_scalar (b j : L) (s : b.rep ⟶ U) :
    pivotalDimension ℂ p b.rep.1 • transferRepresentation p b.rep (of j.rep.1) s =
      r.sMatrix ℂ b j • s := by
  obtain ⟨y,hy⟩ := endomorphism_simple_eq_smul_id ℂ (monodromyLoop p b.rep j.rep)
  have w : r.sMatrix ℂ b j = y * pivotalDimension ℂ p b.rep.1 := by
    rw [sMatrix_eq_loopTrace p r ht,← hy,map_smul]
    change _ * quantumDimension ℂ (𝟙 b.rep.1 ≫ _) = _
    rw [Category.id_comp]
    rfl
  let a := (inductionAdjunction (C := C) ℂ).2
  let E := adjointHomLinearEquiv ℂ a b.rep (𝟙_ C)
  rw [w,mul_comm,mul_smul,transferRepresentation_of]
  congr 1
  apply E.injective
  rw [map_smul]
  change (s.f ≫ (transferEnd ℂ p j.rep.1).f) ≫ a.counit.app _ = _
  erw [Category.assoc,transferEnd_counit,← transfer_precomp p _ s,← monodromyLoop_comp_functional p b.rep j.rep,← hy]
  change (y • 𝟙 _) ≫ _ = _
  rw [Linear.smul_comp,Category.id_comp]
  rfl

open ModularDimension
include hs ht in
theorem transfer_average (b : L) (s : b.rep ⟶ U) :
    pivotalDimension ℂ p b.rep.1 • transferRepresentation p b.rep averageUnit s =
      ((vacuum b : ℂ) * G) • s := by
  have q : averageUnit (C := C) = ∑ j : L, (vacuum j : ℤ) • of j.rep.1 := by
    rw [averageUnit,← forgetRingHom_of,of_eq_sum_simples ℂ]
    simp only [map_sum,map_zsmul,forgetRingHom_of,vacuum_induction]
  have e := s_fixed p hs r ht b
  have nz := sphericalGlobalDimension_ne_zero p hs
  rw [q,← e,sum_mul,sum_smul]
  simp only [map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_comm,transfer_simple_scalar p r ht,← Int.cast_smul_eq_zsmul ℂ,Int.cast_natCast,
    ← mul_smul]
  congr 1
  change _ = r.sMatrix ℂ b j / G * _ * G
  field_simp

end CatLib.InducedUnit
