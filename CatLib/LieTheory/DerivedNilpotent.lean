/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:09:31 +08:00
-/
module

public import CatLib.LieTheory.SolvableTrace
public import CatLib.LieTheory.SolvableSeries

/-! # Nilpotence of the derived algebra of a solvable Lie algebra

Kirillov, Corollary 5.32. -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every element of the derived algebra of a solvable Lie algebra acts nilpotently on a
finite-dimensional module. Brackets kill each irreducible quotient by Lie's theorem. -/
theorem isNilpotent_toEnd_of_mem_derived (k L V : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [IsSolvable L] [AddCommGroup V] [Module k V]
    [LieRingModule L V] [LieModule k L V] [FiniteDimensional k V]
    (z : L) (hz : z ∈ derivedSeries k L 1) : _root_.IsNilpotent (toEnd k L V z) := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    exact ⟨1, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨N, hN, _⟩ := (eq_top_or_exists_le_coatom (⊥ : LieSubmodule k L V)).resolve_left bot_ne_top
    let := quotient_isIrreducible_of_isCoatom N hN
    have hker : derivedSeries k L 1 ≤ (toEnd k L (V ⧸ N)).ker := by
      change ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ ≤ _
      rw [LieSubmodule.lie_le_iff]
      intro x _ y _
      change toEnd k L (V ⧸ N) ⁅x, y⁆ = 0
      ext v
      exact CatLib.RepresentationTheory.solvableIdeal_bracket_acts_trivially k L (V ⧸ N)
        ⊤ x ⟨y, LieSubmodule.mem_top y⟩ v
    have him (v : V) : toEnd k L V z v ∈ N := by
      apply (LieSubmodule.Quotient.mk_eq_zero N).mp
      exact LinearMap.congr_fun (show toEnd k L (V ⧸ N) z = 0 from hker hz)
        (LieSubmodule.Quotient.mk' N v)
    obtain ⟨n, hn⟩ := isNilpotent_toEnd_of_mem_derived k L N z hz
    refine ⟨n + 1, ?_⟩
    ext v
    rw [pow_succ, Module.End.mul_apply]
    let w : N := ⟨toEnd k L V z v, him v⟩
    exact (LieSubmodule.coe_toEnd_pow k L V N z w n).symm.trans
      (by rw [hn]; rfl)
termination_by Module.finrank k V
decreasing_by exact Submodule.finrank_lt (fun h => hN.1 (N.toSubmodule_eq_top.mp h))

/-- A finite-dimensional Lie algebra over an algebraically closed field of characteristic zero
is solvable precisely when its derived algebra is nilpotent. -/
theorem isSolvable_iff_isNilpotent_derived (k L : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] :
    IsSolvable L ↔ LieRing.IsNilpotent (derivedSeries k L 1) := by
  constructor
  · intro h
    apply (LieAlgebra.isNilpotent_iff_forall (R := k)).2
    intro z
    exact isNilpotent_toEnd_of_mem_derived k L (derivedSeries k L 1) z z.property
  · intro h
    exact isSolvable_of_isSolvable_derived k L

end CatLib.LieTheory
