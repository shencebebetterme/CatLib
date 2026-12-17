/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:19:17 +08:00
-/
module

public import CatLib.RepresentationTheory.Chevalley
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.LinearAlgebra.PID

/-! # The solvable radical and the representation trace form -/

@[expose] public section
namespace CatLib.LieTheory
open LieModule LieAlgebra

/-- The quotient by a maximal proper Lie submodule is irreducible. -/
theorem quotient_isIrreducible_of_isCoatom {k L V : Type*} [CommRing k] [LieRing L]
    [LieAlgebra k L] [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    (N : LieSubmodule k L V) (hN : IsCoatom N) : IsIrreducible k L (V ⧸ N) := by
  let q := LieSubmodule.Quotient.mk' N
  have outside : ∃ v : V, v ∉ N := by
    by_contra! h
    exact hN.1 (top_unique fun v _ => h v)
  obtain ⟨v, hv⟩ := outside
  let : Nontrivial (V ⧸ N) := ⟨q v, 0, fun e => hv ((LieSubmodule.Quotient.mk_eq_zero N).mp e)⟩
  apply LieModule.IsIrreducible.mk
  intro P hp
  have le : N ≤ P.comap q := by
    intro v hv
    change q v ∈ P
    rw [show q v = 0 from (LieSubmodule.Quotient.mk_eq_zero N).mpr hv]
    exact P.zero_mem
  have ne : P.comap q ≠ N := by
    intro e
    apply hp
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N w
    apply (LieSubmodule.Quotient.mk_eq_zero N).mpr
    exact e ▸ (show v ∈ P.comap q from hw)
  have htop := hN.2 _ (lt_of_le_of_ne le ne.symm)
  apply top_unique
  intro w _
  obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N w
  change v ∈ P.comap q
  rw [htop]
  exact LieSubmodule.mem_top _

/-- For every finite-dimensional representation over an algebraically closed field
of characteristic zero, the trace pairing kills brackets with a solvable ideal
(Kirillov 5.48). The acting Lie algebra may be infinite-dimensional. -/
theorem traceForm_solvableIdeal_bracket (k L V : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V] [LieRingModule L V]
    [LieModule k L V] [FiniteDimensional k V] (I : LieIdeal k L) [IsSolvable I]
    (x : L) (y : I) (z : L) : traceForm k L V ⁅x, (y : L)⁆ z = 0 := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    rw [traceForm_apply_apply, Subsingleton.elim (_ ∘ₗ _) (0 : V →ₗ[k] V), map_zero]
  | inr h =>
    obtain ⟨N, hN, _⟩ := (eq_top_or_exists_le_coatom (⊥ : LieSubmodule k L V)).resolve_left bot_ne_top
    let := quotient_isIrreducible_of_isCoatom N hN
    let f := toEnd k L V ⁅x, (y : L)⁆ ∘ₗ toEnd k L V z
    have hf (v : V) : f v ∈ N := by
      apply (LieSubmodule.Quotient.mk_eq_zero N).mp
      exact RepresentationTheory.solvableIdeal_bracket_acts_trivially k L (V ⧸ N) I x y
        (LieSubmodule.Quotient.mk' N ⁅z, v⁆)
    change LinearMap.trace k V f = 0
    rw [← LinearMap.trace_restrict_eq_of_forall_mem N.toSubmodule f hf]
    exact traceForm_solvableIdeal_bracket k L N I x y z
termination_by Module.finrank k V
decreasing_by exact Submodule.finrank_lt (fun h => hN.1 (N.toSubmodule_eq_top.mp h))

end CatLib.LieTheory
