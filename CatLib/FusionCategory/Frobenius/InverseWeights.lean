/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:36:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularWeights

/-! # Transporting lower bounds to the opposite change of basis -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


open FusionMultiplicity.Rules.Slots

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem image_lower {q : End ℂ V} (h : LowerBound q) (D : End ℂ W)
    (T : V →ₗ[ℂ] W) (e : ∀ v, T (q v) = D (T v)) {z : ℂ}
    {x : W} (m : x ∈ LinearMap.range T) (ne : x ≠ 0) (d : D x = z • x) : 1 ≤ ‖z‖ := by
  obtain ⟨v,rfl⟩ := m
  by_contra b
  let F := q - z • (1 : End ℂ V)
  have inj : Injective F := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro y hy
    apply (Submodule.mem_bot _).mpr
    by_contra bad
    exact b (h z ((root_iff _ _).mpr (End.hasEigenvalue_of_hasEigenvector
      (x := y) ⟨End.mem_eigenspace_iff.mpr (sub_eq_zero.mp (LinearMap.mem_ker.mp hy)),bad⟩)))
  have act (y) : T (F y) = D (T y) - z • T y := by
    simp only [F,LinearMap.sub_apply,map_sub,LinearMap.smul_apply,End.one_apply,map_smul,e]
  have r (y) (a : y ∈ LinearMap.ker T) : F y ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker,act,LinearMap.mem_ker.mp a,map_zero,smul_zero,sub_zero]
  have k : Injective (F.restrict r) := fun _ _ l => Subtype.ext (inj (congrArg Subtype.val l))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective k (⟨F v,LinearMap.mem_ker.mpr
    (by rw [act,d,sub_self])⟩ : LinearMap.ker T)
  have eq : y.val = v := inj (congrArg Subtype.val hy)
  exact ne (eq ▸ LinearMap.mem_ker.mp y.property)

variable {J : Type} [Fintype J] [DecidableEq J] {L R : (Matrix J J ℂ)ˣ}

theorem opposite {z : ℂ} (h : z ≠ 0) {A : Matrix J J ℂ} (e : changeBasis L R A = z • A) :
    changeBasis L⁻¹ R⁻¹ A = z⁻¹ • A := by
  have a := congrArg (transport L⁻¹ R⁻¹) e
  rw [map_smul] at a
  change changeBasis L⁻¹ R⁻¹ (changeBasis L R A) = z • changeBasis L⁻¹ R⁻¹ A at a
  rw [← changeBasis_mul,inv_mul_cancel,inv_mul_cancel,changeBasis_one] at a
  exact (inv_smul_smul₀ h _).symm.trans (congrArg (z⁻¹ • ·) a.symm)

theorem lower_image {q : End ℂ V} (h : LowerBound q) (T : V →ₗ[ℂ] Matrix J J ℂ)
    (e : ∀ v, T (q v) = changeBasis L R (T v)) (v : V) : BoundedWeights L⁻¹ R⁻¹ (T v) := by
  let D := transport L R
  have a (X) (m : X ∈ LinearMap.range T) : D X ∈ LinearMap.range T := by
    obtain ⟨y,rfl⟩ := m
    exact ⟨q y,e y⟩
  have k : Injective (D.restrict a) := by
    intro X Y d
    have s : changeBasis L R X.val = changeBasis L R Y.val := congrArg Subtype.val d
    have t := congrArg (changeBasis L⁻¹ R⁻¹) s
    rw [← changeBasis_mul,← changeBasis_mul,inv_mul_cancel,inv_mul_cancel,changeBasis_one,
      changeBasis_one] at t
    exact Subtype.ext t
  refine ⟨LinearMap.range T,⟨v,rfl⟩,?_,?_⟩
  · intro X m
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective k ⟨X,m⟩
    rw [← show changeBasis L R y.val = X from congrArg Subtype.val hy,
      ← changeBasis_mul,inv_mul_cancel,inv_mul_cancel,changeBasis_one]
    exact y.property
  intro z X m ne d
  by_cases hz : z = 0
  · simp [hz]
  have b := opposite hz d
  rw [inv_inv,inv_inv] at b
  have t := image_lower h D T e m ne b
  rwa [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hz)] at t


end CatLib.Frobenius.Growth
