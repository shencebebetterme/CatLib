/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:11:01 +08:00
-/
module

public import CatLib.LieTheory.SerreHeight
public import CatLib.LieTheory.SerreKernel
public import CatLib.LieTheory.SerreLower

/-! # Faithfulness for finite type Serre presentations

A nonzero kernel contains a homogeneous element. Commuting with a generator
lowers the sum of absolute root coordinates, so the kernel meets the Cartan
span. There independence follows from the action on the simple generators.
-/

@[expose] public section
namespace CatLib.Serre
open QuantumGroup

variable {I k L : Type*} [Fintype I] [DecidableEq I] [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] (C : CartanDatum I) (hc : C.IsFiniteType)
local notation "A" => Matrix.of C.A
local notation "S" => Matrix.ToLieAlgebra k (A)

include hc in
theorem injective_of_genE_ne_zero (σ : S →ₗ⁅k⁆ L) (he : ∀ i, σ (genE k (A) i) ≠ 0) :
    Function.Injective σ := by
  by_contra hσ
  obtain ⟨μ,x,hx,hne,hσx⟩ := exists_ne_zero_mem_piece_of_not_injective C hc σ hσ
  induction μ using WellFounded.induction
    (measure (fun ν : I → ℤ => ∑ j, (ν j).natAbs)).wf generalizing x with
  | h μ ih =>
    by_cases hμ : μ = 0
    · subst μ
      rw [piece_zero_eq_span, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c,rfl⟩ := hx
      rw [map_sum] at hσx
      simp only [map_smul] at hσx
      have z := sum_smul_H_eq_zero C hc (H := fun i => σ (genH k (A) i))
        (E := fun i => σ (genE k (A) i)) (fun i j => by
          rw [← σ.map_lie, (isSerreFamily_gen (k := k) («A» := (A))).lie_H_E, map_zsmul]
          rfl) he hσx
      exact hne (by simp [z])
    obtain ⟨i,hi⟩ := height_step C hc hμ
    have hw := lie_H_of_mem_piece k C hx i
    rcases hi with h | h
    · exact ih _ h.2 _ (lie_F_mem_piece k C hx i)
        (lie_genF_ne_zero_of_pos k C i hne hw h.1) (by rw [σ.map_lie, hσx, lie_zero])
    · exact ih _ h.2 _ (lie_E_mem_piece k C hx i)
        (lie_genE_ne_zero_of_neg k C i hne hw h.1) (by rw [σ.map_lie, hσx, lie_zero])

end CatLib.Serre
