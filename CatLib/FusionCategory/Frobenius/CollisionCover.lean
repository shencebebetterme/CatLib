/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:14:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CollisionTree
public import CatLib.FusionCategory.Frobenius.RigidIntegrality

/-! # Local groups on the finite covers of the unordered configuration

The subgroups at infinity are specified once in the full Artin group.
One then pulls them back to each intermediate cover of the ordered
configuration. The comparison with the local geometry is explicit in
`CollisionCharts` and `OnConfigurationCovers`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Disk Disk.Intervals ColoredBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ}

/-- Local groups of the unordered configuration, with all base paths.
The trivial subgroup is allowed, for example in degree zero. -/
structure CollisionCharts (n : ℕ) where
  groups : Set (Subgroup (GroupOn n))
  ordered : ∀ L ∈ groups, ∃ (t : CollisionTree n) (a : GroupOn n),
    L ⊓ (endpointPerm n).ker ≤ t.inertia.map (MulAut.conj a).toMonoidHom
  path : ∀ L ∈ groups, ∀ a, L.map (MulAut.conj a).toMonoidHom ∈ groups
  cluster : ∀ m ≤ n, ∃ L ∈ groups, twist (strand n) (n-m) m ∈ L

namespace CollisionCharts
variable (Y : CollisionCharts n)

def above (U : Subgroup (GroupOn n)) : Set (Subgroup U) :=
  (fun L : Subgroup (GroupOn n) => L.comap U.subtype) '' Y.groups

/-- The permutation order suffices as the base-change degree,
simultaneously for every cover. -/
theorem lift {L : Subgroup (GroupOn n)} (h : L ∈ Y.groups) {g : GroupOn n} (hg : g ∈ L) :
    TwistProduct (g ^ orderOf (endpointPerm n g)) := by
  obtain ⟨t,a,le⟩ := Y.ordered L h
  have hp : g ^ orderOf (endpointPerm n g) ∈ (endpointPerm n).ker := by
    rw [MonoidHom.mem_ker,map_pow,pow_orderOf_eq_one]
  obtain ⟨z,hz,he⟩ := le ⟨L.pow_mem hg _,hp⟩
  rw [← he]
  exact (t.product hz).conjugate a

theorem peripheral {I : Type*} (w : Fin n → I) : Peripheral w (Y.above (stabilizer w)) where
  baseChange := by
    rintro _ ⟨L,hL,rfl⟩ b hb
    exact ⟨_,orderOf_pos _,Or.inr (Y.lift hL (g := b.val) hb)⟩
  transverse := by
    intro b hb
    obtain ⟨m,a,hm,he⟩ := disk_collision (g := b.val) hb
    obtain ⟨L,hL,mem⟩ := Y.cluster m hm
    exact ⟨_,⟨_,Y.path L hL a,rfl⟩,show b.val ∈ L.map (MulAut.conj a).toMonoidHom from
      ⟨_,mem,he.symm⟩⟩

end CollisionCharts

/-- [7, Thm. 1.1] in degree-one coordinates for all intermediate
configuration covers, with the comparison to local groups downstairs.
The same charts serve every subgroup between pure and full braids. -/
def OnConfigurationCovers : Prop :=
  ∀ n : ℕ, ∃ Y : CollisionCharts n, ∀ U : Subgroup (GroupOn n), (endpointPerm n).ker ≤ U →
    ∃ X : Compactification U, X.neighborhoods = Y.above U ∧ RigidIntegrality X

theorem OnConfigurationCovers.colored (h : OnConfigurationCovers) : EsnaultGroechenig := by
  intro I n w
  obtain ⟨Y,lift⟩ := h n
  obtain ⟨X,he,eg⟩ := lift (stabilizer w) (pure_le_stabilizer w)
  exact ⟨X,he.symm ▸ Y.peripheral w,eg⟩

end CatLib.Frobenius.External
