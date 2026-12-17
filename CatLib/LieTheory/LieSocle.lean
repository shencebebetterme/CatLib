/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:47:23 +08:00
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Lemmas
public import Mathlib.Algebra.Lie.TensorProduct

/-! # Simple submodules and the socle of a Lie representation -/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory
open LieModule
variable {k L V W : Type*} [Field k] [LieRing L]
    [AddCommGroup V] [Module k V] [LieRingModule L V]
    [AddCommGroup W] [Module k W] [LieRingModule L W]

/-- An atom in the invariant-subspace lattice is an irreducible module. -/
theorem irreducible_of_isAtom {N : LieSubmodule k L V} (h : IsAtom N) :
    IsIrreducible k L N := by
  have := (LieSubmodule.nontrivial_iff_ne_bot k L V).mpr h.1
  have inj : Function.Injective N.incl := fun _ _ e => Subtype.ext e
  apply LieModule.IsIrreducible.mk
  intro U hu
  have nz : U.map N.incl ≠ ⊥ := by
    rw [← LieSubmodule.map_bot (f := N.incl)]
    exact (LieSubmodule.map_injective_of_injective inj).ne hu
  have le : U.map N.incl ≤ N := by
    conv_rhs => rw [← N.map_incl_top]
    exact LieSubmodule.map_mono le_top
  apply LieSubmodule.map_injective_of_injective inj
  rw [N.map_incl_top]
  exact le.antisymm ((isAtom_iff_le_of_ge.mp h).2 _ nz le)

/-- A subspace containing every simple submodule of a completely reducible
Lie representation is the whole representation. -/
theorem eq_top_of_contains_atoms [ComplementedLattice (LieSubmodule k L V)]
    (N : LieSubmodule k L V) (h : ∀ U : LieSubmodule k L V, IsAtom U → U ≤ N) : N = ⊤ :=
  top_unique (sSup_atoms_eq_top (α := LieSubmodule k L V) ▸ sSup_le h)

/-- The underlying vector spaces of the simple submodules span a completely
reducible representation. The subspace being tested need not be invariant. -/
theorem subspace_eq_top_of_contains_atoms [ComplementedLattice (LieSubmodule k L V)]
    (N : Submodule k V) (h : ∀ U : LieSubmodule k L V, IsAtom U → U.toSubmodule ≤ N) : N = ⊤ := by
  have htop := congrArg LieSubmodule.toSubmodule
    (sSup_atoms_eq_top (α := LieSubmodule k L V))
  rw [LieSubmodule.sSup_toSubmodule,LieSubmodule.top_toSubmodule] at htop
  apply top_unique
  rw [← htop]
  apply sSup_le
  rintro _ ⟨U,hU,rfl⟩
  exact h U hU

/-- Sum of the irreducible subrepresentations. -/
def lieSocle (k L V : Type*) [Field k] [LieRing L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] : LieSubmodule k L V :=
  sSup {U | IsAtom U}

/-- Every equivariant image of a completely reducible representation lies in the socle. -/
theorem map_mem_lieSocle [ComplementedLattice (LieSubmodule k L V)]
    (f : V →ₗ⁅k,L⁆ W) (v : V) : f v ∈ lieSocle k L W := by
  suffices (lieSocle k L W).comap f = ⊤ by
    change v ∈ (lieSocle k L W).comap f
    rw [this]
    exact LieSubmodule.mem_top _
  apply eq_top_of_contains_atoms
  intro U hu
  apply LieSubmodule.map_le_iff_le_comap.mp
  by_cases h : U.map f = ⊥
  · rw [h]; exact bot_le
  apply le_sSup
  refine (isAtom_iff_le_of_ge).mpr ⟨h,?_⟩
  intro N nz le
  have m : U ⊓ N.comap f ≠ ⊥ := by
    intro eq
    apply nz
    rw [LieSubmodule.eq_bot_iff]
    intro w hw
    obtain ⟨x,hx,rfl⟩ := (LieSubmodule.mem_map _).mp (le hw)
    have hx' : x ∈ U ⊓ N.comap f := ⟨hx,hw⟩
    rw [eq,LieSubmodule.mem_bot] at hx'
    rw [hx',map_zero]
  exact LieSubmodule.map_le_iff_le_comap.mpr
    (((isAtom_iff_le_of_ge.mp hu).2 _ m inf_le_left).trans inf_le_right)

end CatLib.LieTheory
