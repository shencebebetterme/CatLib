/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:49:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightedLifts

/-! # Solving an arbitrary family of linear equations on the same weights -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000


variable {G : Type} {ι : Type*}

theorem simultaneous (f : ι → G → ℂ) (a : ι → ℂ)
    (fin : ∀ s : Finset ι, ∃ μ : Weights G, ∀ i ∈ s, μ (f i) = a i) :
    ∃ μ : Weights G, ∀ i, μ (f i) = a i := by
  let c (i : ι) := (f i,a i)
  have n : ((0,1) : (G → ℂ) × ℂ) ∉ Submodule.span ℂ (Set.range c) := by
    intro mem
    obtain ⟨v,e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
    obtain ⟨μ,m⟩ := fin v.support
    let L : Dual ℂ ((G → ℂ) × ℂ) := μ.comp (LinearMap.fst _ _ _) - LinearMap.snd _ _ _
    have h : L (0,1) = 0 := by
      rw [← e,Finsupp.sum,map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_smul,show L (c i) = 0 from sub_eq_zero.mpr (m i hi),smul_zero]
    simp [L] at h
  obtain ⟨L,nz,l⟩ := Submodule.exists_le_ker_of_notMem n
  refine ⟨(-L (0,1))⁻¹ • L.comp (LinearMap.inl ℂ (G → ℂ) ℂ),fun i => ?_⟩
  have h : L ((f i,0) + a i • (0,1)) = 0 := by
    rw [show (f i,0) + a i • (0,1) = c i by simp [c]]
    exact l (Submodule.subset_span (Set.mem_range_self i))
  rw [map_add,map_smul,smul_eq_mul] at h
  change (-L (0,1))⁻¹ * L (f i,0) = _
  rw [eq_neg_of_add_eq_zero_left h,← mul_neg,mul_comm (a i),inv_mul_cancel_left₀ (neg_ne_zero.mpr nz)]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The constraint on the vector-valued integral may be membership in any
translate of a subspace, including the image of a coboundary operator. -/
theorem simultaneous_mod (f : ι → G → V) (a : ι → V) (U : ι → Submodule ℂ V)
    (fin : ∀ s : Finset ι, ∃ μ : Weights G, ∀ i ∈ s, lift μ (f i) - a i ∈ U i) :
    ∃ μ : Weights G, ∀ i, lift μ (f i) - a i ∈ U i := by
  let J := {v : ι × Dual ℂ V // U v.1 ≤ LinearMap.ker v.2}
  let u (v : J) (g : G) := v.val.2 (f v.val.1 g)
  let b (v : J) := v.val.2 (a v.val.1)
  have e (v : J) (μ : Weights G) :
      μ (u v) = b v ↔ v.val.2 (lift μ (f v.val.1) - a v.val.1) = 0 := by
    rw [map_sub,sub_eq_zero,show lift μ (f v.val.1) = value μ (f v.val.1) from rfl,pair]
  have t (s : Finset J) : ∃ μ : Weights G, ∀ i ∈ s, μ (u i) = b i := by
    obtain ⟨μ,h⟩ := fin (s.image fun v => v.val.1)
    exact ⟨μ,fun v m => (e v μ).mpr (v.property (h _ (Finset.mem_image_of_mem _ m)))⟩
  obtain ⟨μ,h⟩ := simultaneous u b t
  refine ⟨μ,fun i => ?_⟩
  by_contra ne
  obtain ⟨L,n,k⟩ := Submodule.exists_le_ker_of_notMem ne
  exact n ((e ⟨(i,L),k⟩ μ).mp (h _))

end CatLib.Frobenius.Hodge.Weighted
