/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:00:27 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Small
public import CatLib.HopfAlgebra.Quantum.WeightCyclic

/-! # Homogeneous components of the small quantum group action

Extracting a fixed difference of integral weights is uniform in the module
and involves only the original small generators. In particular this does
not require distinct torus eigenvalues at a root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {k ι : Type u} [Field k] {D : Datum k ι}

private theorem generator_shift (D : Datum k ι) (g : Generator ι) :
    ∃ d : ι → ℤ, ∀ (X : WeightModule D) (v : X.obj.V) (b : ι → ℤ),
      X.p.proj b (X.obj.ρ (generator D g) v) =
        X.obj.ρ (generator D g) (X.p.proj (b-d) v) := by
  have tor (a : Specialized D)
      (h : ∀ (X : WeightModule D) j, ∃ c : k, X.obj.ρ a (X.p.basis j) = c • X.p.basis j)
      (X : WeightModule D) (v : X.obj.V) (b : ι → ℤ) :
      X.p.proj b (X.obj.ρ a v) = X.obj.ρ a (X.p.proj (b-0) v) := by
    rw [sub_zero]
    suffices X.p.proj b * X.obj.ρ a = X.obj.ρ a * X.p.proj b from LinearMap.congr_fun this v
    apply X.p.basis.ext
    intro j
    obtain ⟨c,hc⟩ := h X j
    simp only [Module.End.mul_apply,WeightBasis.proj_basis,hc,map_smul]
    split <;> simp [hc]
  cases g with
  | E i => exact ⟨_,fun X v b => X.proj_dp b .pos i 1 v⟩
  | F i => exact ⟨_,fun X v b => X.proj_dp b .neg i 1 v⟩
  | K i => exact ⟨0,tor (specialize D (torus D i)) (fun X j => ⟨_, X.p.toral j i⟩)⟩
  | Kinv i => exact ⟨0,tor (specialize D (torusInv D i))
      (fun X j => ⟨_, (X.p.toral j).torusInv_apply i⟩)⟩

/-- One element realizes a prescribed weight shift on all modules at once. -/
theorem small_shift_uniform (r : Specialized D) (hr : r ∈ small D) (d : ι → ℤ) :
    ∃ t ∈ small D, ∀ (X : WeightModule D) (v : X.obj.V) (b : ι → ℤ),
      X.p.proj b (X.obj.ρ t v) = X.p.proj b (X.obj.ρ r (X.p.proj (b-d) v)) := by
  let P (y : Specialized D) := ∀ d : ι → ℤ, ∃ t ∈ small D,
    ∀ (X : WeightModule D) (v : X.obj.V) (b : ι → ℤ),
      X.p.proj b (X.obj.ρ t v) = X.p.proj b (X.obj.ρ y (X.p.proj (b-d) v))
  have one : P 1 := by
    intro d
    refine ⟨if d = 0 then 1 else 0,by split <;> simp,?_⟩
    intro X v b
    rw [map_one,Module.End.one_apply]
    have h := LinearMap.congr_fun (X.p.projectors.orth b (b-d)) v
    rw [Module.End.mul_apply,sub_eq_self] at h
    split
    · subst d
      simpa [WeightBasis.projectors] using h.symm
    · rename_i hd
      simpa [hd,WeightBasis.projectors] using h.symm
  obtain ⟨x,rfl⟩ := hr
  suffices ∀ y, P y → P (fromOrdinary D x * y) by
    have H := this 1 one
    rw [mul_one] at H
    exact H d
  induction ((adjoin_range_gen D).ge ⟨⟩ : x ∈ Algebra.adjoin k (Set.range (gen D)))
      using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    rw [fromOrdinary_gen]
    obtain ⟨c,hc⟩ := generator_shift D g
    intro y hy d
    obtain ⟨t,ht,e⟩ := hy (d-c)
    refine ⟨_,mul_mem (generator_mem_small D g) ht,?_⟩
    intro X v b
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hc,hc,e,
      show b - c - (d-c) = b-d by abel]
  | algebraMap a =>
    intro y hy d
    obtain ⟨t,ht,e⟩ := hy d
    refine ⟨a • t,(small D).smul_mem ht a,?_⟩
    intro X v b
    rw [AlgHom.commutes,← Algebra.smul_def,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,map_smul,e]
  | add x z _ _ hx hz =>
    intro y hy d
    obtain ⟨t,ht,e⟩ := hx y hy d
    obtain ⟨u,hu,f⟩ := hz y hy d
    refine ⟨_,add_mem ht hu,?_⟩
    intro X v b
    rw [map_add,map_add,add_mul,map_add,LinearMap.add_apply,LinearMap.add_apply,
      map_add,map_add,e,f]
  | mul x z _ _ hx hz =>
    intro y hy
    rw [map_mul,mul_assoc]
    exact hx _ (hz y hy)

theorem small_shift (X : WeightModule D) (r : Specialized D) (hr : r ∈ small D) (d : ι → ℤ) :
    ∃ t ∈ small D, ∀ (v : X.obj.V) (b : ι → ℤ),
      X.p.proj b (X.obj.ρ t v) = X.p.proj b (X.obj.ρ r (X.p.proj (b-d) v)) := by
  obtain ⟨t,ht,e⟩ := small_shift_uniform r hr d
  exact ⟨t,ht,e X⟩

end CatLib.QuantumGroup.Lusztig.WeightModule
