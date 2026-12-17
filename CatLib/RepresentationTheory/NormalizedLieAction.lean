/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:54:50 +08:00
-/
module

public import CatLib.LieTheory.LieSocle
public import Mathlib.RepresentationTheory.Irreducible

/-! # Restricting an irreducible action to a normalized Lie algebra

A group normalizing the operators of a Lie action permutes the simple Lie
submodules. Their sum is thus a subrepresentation, which must be the whole
space when the group representation is irreducible and finite-dimensional.
-/

@[expose] public section
namespace CatLib.RepresentationTheory
open LieTheory
open scoped MonoidAlgebra

variable {k G L V : Type*} [Field k] [Group G] [LieRing L]
    [AddCommGroup V] [Module k V] [LieRingModule L V]
    (ρ : Representation k G V)
    (normal : ∀ (g : G) (x : L), ∃ y : L, ∀ v : V, ρ g ⁅x,v⁆ = ⁅y,ρ g v⁆)

/-- Pull back a Lie submodule under the action of a normalizing group element. -/
def normalizedComap (g : G) (U : LieSubmodule k L V) : LieSubmodule k L V where
  toSubmodule := U.toSubmodule.comap (ρ g)
  lie_mem := by
    intro x v hv
    obtain ⟨y,hy⟩ := normal g x
    change ρ g ⁅x,v⁆ ∈ U
    rw [hy]
    exact U.lie_mem hv

/-- Pullback along a group element is an order automorphism of the invariant subspaces. -/
def normalizedOrderIso (g : G) : LieSubmodule k L V ≃o LieSubmodule k L V where
  toFun := normalizedComap ρ normal g
  invFun := normalizedComap ρ normal g⁻¹
  left_inv U := by
    ext v
    change ρ g (ρ g⁻¹ v) ∈ U ↔ v ∈ U
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  right_inv U := by
    ext v
    change ρ g⁻¹ (ρ g v) ∈ U ↔ v ∈ U
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  map_rel_iff' := by
    intro U W
    constructor
    · intro h v hv
      have eq : ρ g (ρ g⁻¹ v) = v := by
        rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
      have hw : ρ g (ρ g⁻¹ v) ∈ W :=
        h (show ρ g⁻¹ v ∈ normalizedComap ρ normal g U by
          change ρ g (ρ g⁻¹ v) ∈ U
          rwa [eq])
      rwa [eq] at hw
    · exact fun h _ hv => h hv

include normal in
/-- The socle of the normalized Lie action is invariant under the whole group. -/
theorem apply_mem_lieSocle (g : G) {v : V} (hv : v ∈ lieSocle k L V) :
    ρ g v ∈ lieSocle k L V := by
  let e := normalizedOrderIso ρ normal g
  have le : lieSocle k L V ≤ e (lieSocle k L V) := by
    apply sSup_le
    intro U hu
    apply e.symm_apply_le.mp
    exact le_sSup ((e.symm.isAtom_iff U).mpr hu)
  exact le hv

include normal in
/-- Irreducibility under a normalizing group implies complete reducibility under
the Lie algebra. No algebraic closure or characteristic restriction is needed. -/
theorem semisimple_of_normalized_action [FiniteDimensional k V] [ρ.IsIrreducible] :
    ComplementedLattice (LieSubmodule k L V) := by
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
  let S := lieSocle k L V
  let R : Subrepresentation ρ := ⟨S.toSubmodule, fun g _ hv => apply_mem_lieSocle ρ normal g hv⟩
  obtain ⟨U,hu,-⟩ := (eq_bot_or_exists_atom_le (⊤ : LieSubmodule k L V)).resolve_left top_ne_bot
  have nz : R ≠ ⊥ := by
    intro z
    have le : U ≤ S := le_sSup hu
    have bot : S = ⊥ := (LieSubmodule.toSubmodule_inj _ _).mp
      (congrArg Subrepresentation.toSubmodule z)
    exact hu.1 (eq_bot_iff.mpr (bot ▸ le))
  have top := (IsSimpleOrder.eq_bot_or_eq_top R).resolve_left nz
  apply complementedLattice_of_sSup_atoms_eq_top
  exact (LieSubmodule.toSubmodule_inj _ _).mp (congrArg Subrepresentation.toSubmodule top)

end CatLib.RepresentationTheory
