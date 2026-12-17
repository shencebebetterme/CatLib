/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:35:51 +08:00
-/
module

public import CatLib.LieTheory.Semisimple

/-! # The trace form of a semisimple Lie algebra representation

A perfect Lie algebra with nilpotent action acts trivially. By Cartan's
criterion this applies to the kernel of the trace form on a representation
of a semisimple Lie algebra. The complementary ideal then carries a
nondegenerate trace form and has exactly the same action as the full algebra.
-/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra LieModule
variable (k L M : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- A perfect Lie algebra acts trivially on any nilpotent module. -/
theorem lie_eq_zero_of_perfect_of_nilpotent
    (perfect : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤) [LieModule.IsNilpotent L M]
    (x : L) (m : M) : ⁅x,m⁆ = 0 := by
  have aux (n : ℕ) (y : L) (v : M) : ⁅y,v⁆ ∈ lowerCentralSeries k L M n := by
    induction n generalizing y v with
    | zero => exact LieSubmodule.mem_top _
    | succ n ih =>
      have hy : y ∈ (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆).toSubmodule := by
        rw [perfect]
        exact LieSubmodule.mem_top _
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a,b,rfl⟩ := hz
        rw [← sub_eq_of_eq_add (leibniz_lie (a : L) (b : L) v),lowerCentralSeries_succ]
        apply (⁅(⊤ : LieIdeal k L), lowerCentralSeries k L M n⁆).toSubmodule.sub_mem
        · exact LieSubmodule.lie_mem_lie a.property (ih b v)
        · exact LieSubmodule.lie_mem_lie b.property (ih a v)
      | zero => simp
      | add a b _ _ ha hb => rw [add_lie]; exact (lowerCentralSeries k L M _).toSubmodule.add_mem ha hb
      | smul r y _ h => rw [smul_lie]; exact (lowerCentralSeries k L M _).toSubmodule.smul_mem r h
  obtain ⟨n,hn⟩ := LieModule.IsNilpotent.nilpotent k L M
  exact (LieSubmodule.mem_bot _).mp (hn ▸ aux n x m)

/-- The radical of the trace pairing is an ideal by invariance. -/
noncomputable def traceKernel : LieIdeal k L where
  toSubmodule := LinearMap.ker (traceForm k L M)
  lie_mem := by
    intro x y hy
    change traceForm k L M y = 0 at hy
    apply LinearMap.ext
    intro z
    rw [traceForm_lieInvariant k L M x y z, hy]
    simp

variable [CharZero k] [FiniteDimensional k L] [FiniteDimensional k M] [IsSemisimple k L]

/-- Cartan's criterion on the kernel, which is itself a perfect ideal. -/
theorem traceKernel_trivial (x : L) (hx : x ∈ traceKernel k L M) (v : M) : ⁅x,v⁆ = 0 := by
  let I := traceKernel k L M
  have := semisimple_ideal I
  have h : traceForm k I M = 0 := by
    ext a b
    exact LinearMap.congr_fun (show traceForm k L M a = 0 from a.property) (b : L)
  have nilp := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero h
  have perfect := semisimple_commutator_eq_top k I
  have top : derivedSeries k I 1 = ⊤ := perfect
  rw [top] at nilp
  have : LieModule.IsNilpotent I M := (LieModule.isNilpotent_iff_forall' (R := k)).mpr fun a =>
    (LieModule.isNilpotent_iff_forall' (R := k)).mp nilp ⟨a,LieSubmodule.mem_top _⟩
  exact lie_eq_zero_of_perfect_of_nilpotent k I M perfect ⟨x,hx⟩ v

/-- The ideal complementary to the kernel acts by all the same operators. -/
theorem exists_trace_complement :
    ∃ I : LieIdeal k L, (traceForm k I M).Nondegenerate ∧
      ∀ x : L, ∃ y : I, ∀ m : M, ⁅x,m⁆ = ⁅y,m⁆ := by
  let N := traceKernel k L M
  let I := LieIdeal.killingCompl k L N
  have hc : IsCompl N I := N.isCompl_killingCompl
  have cover (x : L) : ∃ y : I, ∀ m : M, ⁅x,m⁆ = ⁅y,m⁆ := by
    obtain ⟨a,ha,b,hb,eq⟩ := (LieSubmodule.mem_sup N I x).mp (by rw [hc.sup_eq_top]; exact LieSubmodule.mem_top _)
    refine ⟨⟨b,hb⟩, fun m => ?_⟩
    rw [← eq,add_lie,traceKernel_trivial k L M _ ha, zero_add]
    rfl
  refine ⟨I,?_,cover⟩
  refine (traceForm_isSymm k I M).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro x hx
  have hn : (x : L) ∈ N := by
    change traceForm k L M x = 0
    apply LinearMap.ext
    intro z
    obtain ⟨y,hy⟩ := cover z
    change traceForm k L M x z = 0
    have eq : toEnd k L M z = toEnd k I M y := LinearMap.ext hy
    rw [traceForm_apply_apply, eq]
    exact hx y
  exact Subtype.ext ((LieSubmodule.mem_bot _).mp (hc.inf_eq_bot ▸
    (show (x : L) ∈ N ⊓ I from ⟨hn,x.property⟩)))

end CatLib.LieTheory
