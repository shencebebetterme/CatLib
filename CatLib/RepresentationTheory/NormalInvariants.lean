/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:33:51 +08:00
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Fixed vectors for a normal subgroup

This is the representation-theoretic argument in EGNO 4.12.2. A normal
subgroup whose action admits a common unitriangular flag acts trivially
in a semisimple representation. For a faithful representation this forces
the subgroup itself to be trivial. No algebraic group structure is assumed.
-/

@[expose] public section
namespace CatLib.RepresentationTheory

section Invariants
variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (U : Subgroup G) [U.Normal]

/-- The fixed vectors of a normal subgroup form a subrepresentation of the whole group. -/
noncomputable def normalInvariants : Subrepresentation ρ where
  toSubmodule := Representation.invariants (ρ.comp U.subtype)
  apply_mem_toSubmodule g _ hv := ρ.le_comap_invariants U g hv

@[simp] theorem mem_normalInvariants (v : V) :
    v ∈ normalInvariants ρ U ↔ ∀ u : U, ρ u v = v := Iff.rfl

/-- A full space of fixed vectors means the restriction to the subgroup is trivial. -/
theorem isTrivial_of_normalInvariants_eq_top (h : normalInvariants ρ U = ⊤) :
    Representation.IsTrivial (ρ.comp U.subtype) where
  out u := LinearMap.ext fun v =>
    (mem_normalInvariants ρ U v).mp (by rw [h]; exact Submodule.mem_top) u

omit [U.Normal] in
/-- The restriction of a faithful action can be trivial only on the trivial subgroup. -/
theorem eq_bot_of_faithful_of_isTrivial (faithful : Function.Injective ρ)
    (trivial : Representation.IsTrivial (ρ.comp U.subtype)) : U = ⊥ := by
  refine eq_bot_iff.mpr fun u hu => ?_
  change u = 1
  apply faithful
  rw [map_one]
  exact trivial.out ⟨u, hu⟩

end Invariants

section CompleteReducibility
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (U : Subgroup G) [U.Normal]

/-- In an irreducible representation, one nonzero fixed vector for a normal
subgroup forces every vector to be fixed. -/
theorem isTrivial_of_irreducible_of_normal_fixed [ρ.IsIrreducible] {v : V} (hv : v ≠ 0)
    (fixed : ∀ u : U, ρ u v = v) : Representation.IsTrivial (ρ.comp U.subtype) := by
  apply isTrivial_of_normalInvariants_eq_top ρ U
  apply (eq_bot_or_eq_top _).resolve_left
  intro e
  have mem := (mem_normalInvariants ρ U v).mpr fixed
  rw [e] at mem
  exact hv ((Submodule.mem_bot k).mp mem)

/-- In a completely reducible representation, a complement to the fixed
vectors would itself contain a nonzero fixed vector unless it were zero. -/
theorem isTrivial_of_semisimple_of_normal_fixed [ρ.IsSemisimpleRepresentation]
    (fixed : ∀ W : Subrepresentation ρ, W ≠ ⊥ → ∃ v ∈ W, v ≠ 0 ∧ ∀ u : U, ρ u v = v) :
    Representation.IsTrivial (ρ.comp U.subtype) := by
  apply isTrivial_of_normalInvariants_eq_top ρ U
  obtain ⟨W, hW⟩ := exists_isCompl (normalInvariants ρ U)
  have zero : W = ⊥ := by
    by_contra ne
    obtain ⟨v, hv, nz, inv⟩ := fixed W ne
    have mem : v ∈ normalInvariants ρ U ⊓ W := ⟨(mem_normalInvariants ρ U v).mpr inv, hv⟩
    rw [hW.inf_eq_bot] at mem
    exact nz ((Submodule.mem_bot k).mp mem)
  rw [zero] at hW
  exact eq_top_of_isCompl_bot hW

end CompleteReducibility

section Flag
variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)

/-- A common unitriangular flag is a finite increasing filtration from zero to
the whole space on which the group acts trivially on each successive quotient.
The condition on differences also implies stability of each step. -/
def HasUnitriangularFlag : Prop :=
  ∃ F : ℕ → Submodule k V, Monotone F ∧ F 0 = ⊥ ∧ (∃ n, F n = ⊤) ∧
    ∀ n (g : G) ⦃v : V⦄, v ∈ F (n + 1) → ρ g v - v ∈ F n

/-- Every nonzero stable submodule contains a nonzero invariant. If a chosen
vector is moved by some group element, its nonzero difference belongs to a
strictly earlier step of the filtration. -/
theorem exists_nonzero_fixed_of_flag (flag : HasUnitriangularFlag ρ)
    (W : Submodule k V) (ne : W ≠ ⊥)
    (stable : ∀ (g : G) ⦃v : V⦄, v ∈ W → ρ g v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  obtain ⟨F, _, start, ⟨n, stop⟩, lower⟩ := flag
  obtain ⟨v, hv, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have mem : v ∈ F n := by rw [stop]; exact Submodule.mem_top
  clear stop
  induction n generalizing v with
  | zero =>
    rw [start] at mem
    exact (nz ((Submodule.mem_bot k).mp mem)).elim
  | succ n ih =>
    by_cases h : ∀ g : G, ρ g v = v
    · exact ⟨v, hv, nz, h⟩
    obtain ⟨g, hg⟩ := not_forall.mp h
    exact ih _ (W.sub_mem (stable g hv) hv) (sub_ne_zero.mpr hg) (lower n g mem)

end Flag

section NormalFlag
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (U : Subgroup G) [U.Normal] [ρ.IsSemisimpleRepresentation]

/-- The group-theoretic implication of EGNO 4.12.2 for a normal subgroup
acting by upper unitriangular matrices in a common basis. -/
theorem isTrivial_of_semisimple_of_normal_flag (flag : HasUnitriangularFlag (ρ.comp U.subtype)) :
    Representation.IsTrivial (ρ.comp U.subtype) := by
  apply isTrivial_of_semisimple_of_normal_fixed ρ U
  intro W ne
  exact exists_nonzero_fixed_of_flag _ flag W.toSubmodule
    (fun e => ne (Subrepresentation.toSubmodule_injective e))
    (fun g _ hv => W.apply_mem_toSubmodule g hv)

/-- A faithful semisimple representation rules out nontrivial normal subgroups
acting through a common unitriangular flag. -/
theorem eq_bot_of_faithful_of_normal_flag (faithful : Function.Injective ρ)
    (flag : HasUnitriangularFlag (ρ.comp U.subtype)) : U = ⊥ :=
  eq_bot_of_faithful_of_isTrivial ρ U faithful (isTrivial_of_semisimple_of_normal_flag ρ U flag)

end NormalFlag
end CatLib.RepresentationTheory
