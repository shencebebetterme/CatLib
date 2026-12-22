/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:09:38 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Crossing
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Nonvanishing of the vacuum row and column by rigidity -/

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

namespace Channels
variable (c : Channels)

def q : J ⊗ J ⟶ 𝟙_ S := c.proj 0 ≫ unitIso.hom

theorem q_ne : c.q ≠ 0 := by
  intro e
  exact c.proj_ne 0 ((cancel_mono unitIso.hom).mp (e.trans (zero_comp ..).symm))

include c in
theorem pairing : Nonempty (ExactPairing J J) := by
  let E := tensorRightHomLinearEquiv ℂ J J (Jᘁ : S) (𝟙_ S)
  let g := E c.q ≫ (λ_ (Jᘁ : S)).hom
  have n : g ≠ 0 := by
    intro e
    exact c.q_ne (E.injective (by
      rw [map_zero]
      exact (cancel_mono (λ_ (Jᘁ : S)).hom).mp (e.trans (zero_comp ..).symm)))
  let _ := simple_rightDual ℂ J
  let _ := isIso_of_hom_simple n
  exact ⟨exactPairingCongrRight (asIso g)⟩

theorem bend_left (i) :
    c.inc 0 ▷ J ≫ (α_ J J J).hom ≫ J ◁ c.proj i ≠ 0 := by
  let _ := c.pairing.some
  obtain ⟨a,h⟩ := (finrank_eq_one_iff_of_nonzero' _ (c.inc_ne 0)).mp (square 0)
    (unitIso.hom ≫ η_ J J)
  intro e
  apply c.proj_ne i
  apply (tensorLeftHomLinearEquiv ℂ J J J (line i)).injective
  rw [map_zero]
  change (λ_ J).inv ≫ (η_ J J) ▷ J ≫ (α_ J J J).hom ≫ J ◁ c.proj i = 0
  rw [← id_comp (η_ J J),← unitIso.inv_hom_id,assoc,←h,Linear.comp_smul,
    smul_whiskerRight,comp_whiskerRight,Linear.smul_comp,assoc,e]
  simp

theorem bend_right (i) :
    c.inc i ▷ J ≫ (α_ J J J).hom ≫ J ◁ c.q ≫ (ρ_ J).hom ≠ 0 := by
  let _ := c.pairing.some
  have d : Module.finrank ℂ (J ⊗ J ⟶ 𝟙_ S) = 1 :=
    (Linear.homCongr ℂ (Iso.refl _) unitIso.symm).finrank_eq.trans
      ((simple_hom_finrank_swap ℂ (line 0) _).symm.trans (square 0))
  obtain ⟨a,h⟩ := (finrank_eq_one_iff_of_nonzero' _ c.q_ne).mp d (ε_ J J)
  intro e
  apply c.inc_ne i
  apply (tensorRightHomLinearEquiv ℂ (line i) J J J).symm.injective
  rw [map_zero]
  change c.inc i ▷ J ≫ (α_ J J J).hom ≫ J ◁ (ε_ J J) ≫ (ρ_ J).hom = 0
  rw [←h,whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,e,smul_zero]

theorem vacuum :
    ∃ a : ℂ, a ≠ 0 ∧ c.basis 0 = a • (c.q ▷ J ≫ (λ_ J).hom) := by
  let g := unitIso.hom ▷ J ≫ (λ_ J).hom
  have n : g ≠ 0 := by
    let _ : IsIso g := by unfold g; infer_instance
    intro h
    exact id_nonzero J (by simpa only [h,comp_zero] using (IsIso.inv_hom_id g).symm)
  obtain ⟨a,h⟩ := (finrank_eq_one_iff_of_nonzero' g n).mp (outgoing 0) (c.out 0)
  refine ⟨a,fun e => c.nz 0 (by rw [←h,e,zero_smul]),?_⟩
  rw [basis_apply,path,←h,Linear.comp_smul,q,comp_whiskerRight,assoc]

theorem last :
    ∃ a : ℂ, a ≠ 0 ∧ c.basis 5 = a • (c.proj 5 ▷ J ≫ c.proj 5) := by
  obtain ⟨a,h⟩ := (finrank_eq_one_iff_of_nonzero' _ (c.proj_ne 5)).mp (outgoing 5) (c.out 5)
  exact ⟨a,fun e => c.nz 5 (by rw [←h,e,zero_smul]),by
    rw [basis_apply,path,←h,Linear.comp_smul]⟩

include c in
theorem eigen_ne (i) : eigen i ≠ 0 := by
  intro h
  apply c.proj_ne i
  apply (cancel_epi (β_ J J).hom).mp
  rw [eigen_out,h,zero_smul,comp_zero]

theorem row (i) : c.basis.coord 0 (act J (half J) (c.basis i)) ≠ 0 := by
  let g := c.inc 0 ▷ J ≫ (α_ J J J).hom ≫ J ◁ c.proj i ≫ (β_ J (line i)).hom
  have n : g ≠ 0 := by
    intro h
    apply c.bend_left i
    apply (cancel_mono (β_ J (line i)).hom).mp
    simpa only [assoc,zero_comp] using h
  let U := whiskerRightIso unitIso J ≪≫ λ_ J
  let _ : Simple (line 0 ⊗ J) := Simple.of_iso U
  obtain ⟨s,h⟩ := (IsMultifusionCategory.semisimple (k:=ℂ) _).simple_map_retract n
  obtain ⟨a,e⟩ := (finrank_eq_one_iff_of_nonzero' _ (c.nz i)).mp (outgoing i) (s ≫ U.hom)
  intro u
  have v := c.coord 0 (act J (half J) (c.basis i))
  rw [u,zero_smul,basis_apply,path,rotate _ _ _ (eigen_out i _),Linear.comp_smul] at v
  have m : g ≫ c.out i = 0 := by
    simpa only [g,assoc] using (smul_eq_zero.mp v).resolve_left (c.eigen_ne i)
  have d : g ≫ s ≫ U.hom = 0 := by rw [←e,Linear.comp_smul,m,smul_zero]
  rw [←assoc,h,id_comp] at d
  exact id_nonzero J (by simpa only [d,comp_zero] using U.inv_hom_id.symm)

theorem q_eigen : (β_ J J).hom ≫ c.q = eigen 0 • c.q := by
  rw [q,←assoc,eigen_out,Linear.smul_comp]

theorem column (i) : c.basis.coord i (act J (half J) (c.basis 0)) ≠ 0 := by
  intro u
  obtain ⟨a,n,e⟩ := c.vacuum
  have v := c.coord i (act J (half J) (c.basis 0))
  rw [u,zero_smul,e,map_smul,rotate _ _ _ c.q_eigen,braiding_tensorUnit_right,
    assoc,Iso.inv_hom_id,comp_id,Linear.comp_smul,Linear.comp_smul] at v
  exact c.bend_right i ((smul_eq_zero.mp ((smul_eq_zero.mp v).resolve_left n)).resolve_left
    (c.eigen_ne 0))

end Channels
end CatLib.WZW.ExceptionalThree
