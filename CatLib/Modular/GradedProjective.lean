/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:30:47 +08:00
-/
module

public import CatLib.Modular.GroupPresentation
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Projective modular actions on arbitrary graded spaces -/

@[expose] public section
noncomputable section
namespace CatLib.GradedModular
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

section
variable (k W : Type*) [Field k] [AddCommGroup W] [Module k W]

/-- The subgroup of nonzero scalars, also for an infinite-dimensional space. -/
def scalars : Subgroup (W ≃ₗ[k] W) :=
  (DistribMulAction.toModuleAut k W : kˣ →* W ≃ₗ[k] W).range

instance : (scalars k W).Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨c,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro f
  exact LinearEquiv.ext fun x => map_smul f (c : k) x

abbrev PGL := (W ≃ₗ[k] W) ⧸ scalars k W

def project : (W ≃ₗ[k] W) →* PGL k W := QuotientGroup.mk' _

theorem project_eq (f g : W ≃ₗ[k] W) (c : kˣ) (h : ∀ x, f x = (c : k) • g x) :
    project k W f = project k W g := by
  let a := (DistribMulAction.toModuleAut k W : kˣ →* W ≃ₗ[k] W) c
  have e : f = a * g := LinearEquiv.ext h
  have z : project k W a = 1 := (QuotientGroup.eq_one_iff a).mpr ⟨c,rfl⟩
  rw [e,map_mul,z,one_mul]

end

variable {k : Type*} [Field k] {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (s t : ∀ i, W i ≃ₗ[k] W i)

def total : (⨁ i, W i) ≃ₗ[k] (⨁ i, W i) := DirectSum.congrLinearEquiv s

theorem total_apply (x : ⨁ i, W i) (i : ι) : total s x i = s i (x i) := rfl

/-- A common multiplier gives a projective action on the entire direct sum. -/
theorem existsUnique (c : kˣ)
    (four : ∀ i x, s i (s i (s i (s i x))) = x)
    (cube : ∀ i x, s i (t i (s i (t i (s i (t i x))))) = (c : k) • s i (s i x)) :
    ∃! r : SL(2,ℤ) →* PGL k (⨁ i, W i),
      r S = project k _ (total s) ∧ r T = project k _ (total t) := by
  apply ModularGroupPresentation.existsUnique_hom
  · rw [← map_pow,← map_one (project k (⨁ i, W i))]
    apply congrArg
    apply LinearEquiv.ext
    intro x
    apply DFinsupp.ext
    intro i
    simp only [pow_succ,pow_zero,one_mul,LinearEquiv.mul_apply,total_apply]
    exact four i (x i)
  rw [← map_mul,← map_pow,← map_pow]
  apply project_eq _ _ _ _ c
  intro x
  apply DFinsupp.ext
  intro i
  simp only [pow_succ,pow_zero,one_mul,LinearEquiv.mul_apply,total_apply]
  exact cube i (x i)

end CatLib.GradedModular
