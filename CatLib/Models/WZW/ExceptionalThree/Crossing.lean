/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:07:11 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Channels

/-! # The channel action and its ribbon trace -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open Category BraidedCategory MonoidalLinear ThreeStrands
open scoped Classical

theorem twist_scalar (i) : twistScalar ℂ R (labels i) = phase i := by
  apply smul_left_injective ℂ (id_nonzero (line i))
  exact (twistScalar_smul_id ℂ R (labels i)).trans (twist i)

theorem trivial : R.θ.hom.app J = 𝟙 J := by
  rw [twist,show phase 5 = 1 from rfl,one_smul]

theorem crossing (i : I) :
    ∃ z : ℂ, ∀ f : J ⊗ J ⟶ line i, (β_ J J).hom ≫ f = z • f := by
  have d := (simple_hom_finrank_swap ℂ (line i) (J ⊗ J)).symm.trans (square i)
  obtain ⟨p,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (lt_of_lt_of_le
    (by decide : 0<1) d.symm.le)
  have s := (finrank_eq_one_iff_of_nonzero' _ n).mp d
  obtain ⟨z,e⟩ := s ((β_ J J).hom ≫ p)
  refine ⟨z,fun f => ?_⟩
  obtain ⟨x,rfl⟩ := s f
  rw [Linear.comp_smul,←e,smul_comm]

def eigen (i : I) := (crossing i).choose

theorem eigen_out (i) (f : J ⊗ J ⟶ line i) :
    (β_ J J).hom ≫ f = eigen i • f := (crossing i).choose_spec f

theorem eigen_in (i) (f : line i ⟶ J ⊗ J) :
    f ≫ (β_ J J).hom = eigen i • f := by
  obtain ⟨c⟩ := channels
  obtain ⟨x,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (c.inc_ne i)).mp (square i) f
  obtain ⟨y,h⟩ := (finrank_eq_one_iff_of_nonzero' _ (c.inc_ne i)).mp (square i)
    (c.inc i ≫ (β_ J J).hom)
  have e := congrArg (· ≫ c.proj i) h
  rw [Linear.smul_comp,assoc,eigen_out,Linear.comp_smul,c.retr] at e
  rw [Linear.smul_comp,←h,smul_left_injective ℂ (id_nonzero _) e,smul_comm]

theorem channel_scalar (i) :
    channelCrossing ℂ R (labels 5) (labels i) = eigen i • LinearMap.id := by
  apply LinearMap.ext
  intro f
  change f ≫ (twistScalar ℂ R (labels 5) • (β_ J J).hom) = eigen i • f
  rw [twist_scalar,show phase 5 = 1 from rfl,one_smul,eigen_in]

theorem eigen_sq (i) : eigen i ^ 2 = phase i := by
  obtain ⟨c⟩ := channels
  have h := channelCrossing_sq ℂ R (labels 5) (labels i) (c.inc i)
  rw [channel_scalar,twist_scalar] at h
  apply smul_left_injective ℂ (c.inc_ne i)
  simpa only [LinearMap.smul_apply,LinearMap.id_apply,smul_smul,pow_two] using h

theorem eigen_trace : ∑ i, (dim i : ℂ)*eigen i = dim 5 := by
  let _ := Fintype.ofEquiv I labels
  have e := twist_sq_dimension ℂ R (labels 5)
  rw [← Equiv.sum_comp labels,twist_scalar,show phase 5 = 1 from rfl,one_pow,one_mul] at e
  have tr (i) : LinearMap.trace ℂ _ (channelCrossing ℂ R (labels 5) (labels i)) =
      eigen i := by
    rw [channel_scalar,map_smul,LinearMap.trace_id,smul_eq_mul]
    change eigen i * (Module.finrank ℂ (line i ⟶ J ⊗ J) : ℂ) = eigen i
    rw [square,Nat.cast_one,mul_one]
  have d (i) : ribbonSimpleDimensionOver ℂ R (labels i) = (dim i : ℂ) := ribbon_dim i
  simp_rw [tr,d] at e
  exact e.symm

theorem Channels.eigenvector (c : Channels) (i) :
    act J (first J) (c.basis i) = eigen i • c.basis i := by
  rw [act_apply,c.basis_apply]
  change (β_ J J).hom ▷ J ≫ c.proj i ▷ J ≫ c.out i = _
  rw [←comp_whiskerRight_assoc,eigen_out,smul_whiskerRight,Linear.smul_comp]
  rfl

theorem rotate {Y : S} (p : J ⊗ J ⟶ Y) (r : Y ⊗ J ⟶ J) (z : ℂ)
    (h : (β_ J J).hom ≫ p = z • p) :
    act J (half J) (p ▷ J ≫ r) =
    z • ((α_ J J J).hom ≫ J ◁ p ≫ (β_ J Y).hom ≫ r) := by
  rw [act_apply]
  change (((α_ J J J).hom ≫ (β_ J (J ⊗ J)).hom) ≫ (β_ J J).hom ▷ J) ≫ _ = _
  rw [assoc,assoc,←comp_whiskerRight_assoc,h,smul_whiskerRight,Linear.smul_comp,
    Linear.comp_smul,Linear.comp_smul,←braiding_naturality_right_assoc]

end CatLib.WZW.ExceptionalThree
