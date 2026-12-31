/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:17:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimultaneousWeights

/-! # Linear constraints on a single section in all coefficient ranks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G : Type} {ι : Type*}

/-- Impose one finite-dimensional affine constraint for each index.
Both the space and the dimension can depend on the index. -/
theorem simultaneous_dependent (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (f : ∀ i, G → V i) (a : ∀ i, V i) (U : ∀ i, Submodule ℂ (V i))
    (fin : ∀ s : Finset ι, ∃ μ : Weights G, ∀ i ∈ s, lift μ (f i) - a i ∈ U i) :
    ∃ μ : Weights G, ∀ i, lift μ (f i) - a i ∈ U i := by
  let J := {v : Σ i : ι, Dual ℂ (V i) // U v.1 ≤ LinearMap.ker v.2}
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
  exact n ((e ⟨⟨i,L⟩,k⟩ μ).mp (h _))

end CatLib.Frobenius.Hodge.Weighted
