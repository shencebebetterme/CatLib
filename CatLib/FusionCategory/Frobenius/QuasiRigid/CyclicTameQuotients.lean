/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:35:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.PrimaryRoots
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-! # Finite tame quotients from the primary generators

The finite quotients that kill the p-primary elements have unique
cyclic Sylow subgroups. Apply Mathlib's criterion for a finite
nilpotent Z-group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

open Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] {p r : ℕ}

/-- Each prime distinct from p admits a primary generator up to
conjugation by primary elements of residue characteristic. -/
def PrimarySpans (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ r : ℕ, r.Prime → r ≠ p → ∃ t : G, Primary r t ∧
    ∀ x : G, Primary r x → ∃ y : G, Primary p y ∧
      y * x * y⁻¹ ∈ closure (Subgroup.zpowers t : Set G)

namespace PrimarySpans

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem of_power (x : G) {n : ℕ} (e : x^(r^n) = 1) : Primary r x := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_mul,e,one_pow]

variable {B : Type} [Group B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
  {f : G →* B}

private theorem cyclic_sylow (h : PrimarySpans p G) (c : Continuous f) (onto : Surjective f)
    (kill : ∀ x : G, Primary p x → f x = 1) (r : ℕ) (hr : r.Prime) :
    ∃ t : B, ∀ P : Sylow r B, (P : Subgroup B) = Subgroup.zpowers t := by
  obtain ⟨a,ha,gen⟩ : ∃ a : B, Primary r a ∧ ∀ b : B, Primary r b → b ∈ Subgroup.zpowers a := by
    by_cases e : r = p
    · subst r
      refine ⟨1,of_power _ (one_pow (p^0)),?_⟩
      intro b hb
      obtain ⟨x,rfl⟩ := onto b
      obtain ⟨z,hz,ez⟩ := hb.lift hr c
      rw [← ez,kill z hz]
      exact Subgroup.one_mem _
    obtain ⟨a,ha,k⟩ := h r hr e
    refine ⟨f a,ha.map f c,?_⟩
    intro b hb
    obtain ⟨x,rfl⟩ := onto b
    obtain ⟨z,hz,ez⟩ := hb.lift hr c
    obtain ⟨y,hy,m⟩ := k z hz
    have l : closure (Subgroup.zpowers a : Set G) ⊆
        f ⁻¹' (Subgroup.zpowers (f a) : Set B) :=
      closure_minimal (show Subgroup.zpowers a ≤ (Subgroup.zpowers (f a)).comap f from
        Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _)) ((isClosed_discrete _).preimage c)
    have w : f (y*z*y⁻¹) ∈ Subgroup.zpowers (f a) := l m
    rwa [map_mul,map_mul,map_inv,kill y hy,ez,inv_one,mul_one,one_mul] at w
  refine ⟨a,fun P => (P.is_maximal' ?_ ?_).symm⟩
  · obtain ⟨n,hn⟩ := (ha.eventually_mem ((isOpen_discrete {1}).mem_nhds (mem_singleton 1))).exists
    change a^(r^n) = 1 at hn
    intro b
    obtain ⟨m,e⟩ := Subgroup.mem_zpowers_iff.mp b.property
    refine ⟨n,Subtype.ext ?_⟩
    change b.val^(r^n) = 1
    rw [← e,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hn,one_zpow]
  intro b hb
  obtain ⟨n,hn⟩ := P.isPGroup' ⟨b,hb⟩
  exact gen _ (of_power _ (congrArg Subtype.val hn))

theorem cyclic (h : PrimarySpans p G) (c : Continuous f) (onto : Surjective f)
    (kill : ∀ x : G, Primary p x → f x = 1) : IsCyclic B := by
  have : IsZGroup B := by
    constructor
    intro r hr P
    obtain ⟨t,e⟩ := cyclic_sylow h c onto kill r hr
    rw [e P]
    infer_instance
  have : Group.IsNilpotent B := by
    apply ((Group.isNilpotent_of_finite_tfae (G := B)).out 4 1).mp
    intro r hr P
    obtain ⟨t,e⟩ := cyclic_sylow h c onto kill r hr.out
    have : Subsingleton (Sylow r B) :=
      ⟨fun M L => Sylow.ext ((e M).trans (e L).symm)⟩
    exact P.normal_of_subsingleton
  infer_instance

end PrimarySpans

end CatLib.Frobenius.External.Companion
