/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:53:51 +08:00
-/
module

public import CatLib.LieTheory.LieGroups

/-! # Restricting smooth group operations to open subgroups

Kirillov, Theorem 2.6 and Corollaries 2.10 and 3.43. -/

@[expose] public section

open scoped Manifold ContDiff
open TopologicalSpace
namespace CatLib.LieTheory

variable {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G]

/-- An open subgroup is a Lie group in the inherited open-submanifold charts. -/
theorem openSubgroup_lieGroup (S : Subgroup G) (ho : IsOpen (S : Set G)) :
    let U : Opens G := ⟨S, ho⟩
    letI : ChartedSpace H S := inferInstanceAs (ChartedSpace H U)
    LieGroup I ∞ S := by
  let U : Opens G := ⟨S, ho⟩
  let : ChartedSpace H S := inferInstanceAs (ChartedSpace H U)
  have hc : ContMDiff I I ∞ ((↑) : S → G) := contMDiff_subtype_val (U := U)
  exact
    { toIsManifold := inferInstanceAs (IsManifold I ∞ U)
      contMDiff_mul := (ContMDiff.subtypeVal_comp_iff U _).mp
        ((hc.comp contMDiff_fst).mul (hc.comp contMDiff_snd))
      contMDiff_inv := (ContMDiff.subtypeVal_comp_iff U _).mp hc.inv }
open scoped Topology

/-- The conjugacy orbit of each element of a discrete normal subgroup is connected and constant. -/
theorem discrete_normal_le_center {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] (N : Subgroup G) [N.Normal] [DiscreteTopology N] : N ≤ Subgroup.center G := by
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  let c (a : G) : N := ⟨a * n * a⁻¹, Subgroup.Normal.conj_mem inferInstance n hn a⟩
  have hc : Continuous c := (continuous_id.mul_const n |>.mul continuous_inv).subtype_mk _
  have he : c g = c 1 := PreconnectedSpace.constant inferInstance hc
  have he' : g * n * g⁻¹ = n := by simpa [c] using congrArg Subtype.val he
  exact (eq_mul_inv_iff_mul_eq.mp (by simpa using he'.symm)).symm

/-- A homomorphism into a connected topological group is onto if its range is an identity neighborhood. -/
theorem surjective_of_identity_nhds_range {G H : Type*} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H] (f : G →* H)
    (hf : Set.range f ∈ 𝓝 (1 : H)) : Function.Surjective f := by
  have htop := closure_eq_top_of_identity_nhds hf
  have hle : Subgroup.closure (Set.range f) ≤ f.range := (Subgroup.closure_le (K := f.range)).2 (by rfl)
  rw [htop] at hle
  exact fun h ↦ hle (Subgroup.mem_top h)

end CatLib.LieTheory
