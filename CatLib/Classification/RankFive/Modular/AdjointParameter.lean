/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:48:50 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointDimensions
public import CatLib.NumberTheory.ReciprocalPair
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-! # Recovering the two orientations of an adjoint A₂ tensor form

Writing the dimension as `1 + q + q⁻¹` turns its cubic into the
seventh cyclotomic polynomial. The global dimension determines the
unordered reciprocal pair without using a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The two choices of orientation are the roots of a reciprocal quadratic. -/
theorem parameter_of_cubic {x : ℂ} (h : x ^ 3 - 2 * x ^ 2 - x + 1 = 0) :
    ∃ q : ℂ, IsPrimitiveRoot q 7 ∧ x = 1 + q + q⁻¹ := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x - 1) ^ 2 - 4) (by decide : 0 < 2)
  let q := (x - 1 + z)/2
  have e : q ^ 2 + (1-x)*q + 1 = 0 := by
    dsimp [q]
    linear_combination hz / 4
  have nq : q ≠ 0 := fun hq => by rw [hq] at e; norm_num at e
  have eq : x = 1 + q + q⁻¹ := by
    apply mul_right_cancel₀ nq
    rw [add_mul,inv_mul_cancel₀ nq]
    linear_combination -e
  rw [eq] at h
  have p : q ^ 7 = 1 := by
    field_simp at h
    linear_combination (q-1) * h
  refine ⟨q,isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
    ((Polynomial.mem_nthRootsFinset (by decide) _).mpr p) ?_,eq⟩
  intro v
  rw [v] at h
  norm_num at h

private theorem cubic_inj {x y : ℂ} (a : x ^ 3 - 2 * x ^ 2 - x + 1 = 0)
    (b : y ^ 3 - 2 * y ^ 2 - y + 1 = 0) (h : x ^ 2 = y ^ 2) : x = y := by
  have nz : x ^ 2 ≠ 1 := by
    intro eq
    have t : x * (x ^ 2 - 1) = 2 * x ^ 2 - 1 := by linear_combination a
    rw [eq] at t
    norm_num at t
  apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
  calc
    x * (x ^ 2 - 1) = 2 * x ^ 2 - 1 := by linear_combination a
    _ = y * (x ^ 2 - 1) := by rw [h]; linear_combination -b

variable {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} {f : Fin 5 ≃ SimpleClass D}
    (h : categoryTable ℂ e = rule) (k : categoryTable ℂ f = rule)
    (p : PivotalStructure C) (hp : p.IsSpherical)
    (r : PivotalStructure D) (hr : r.IsSpherical)
local notation "x" => pivotalDimension ℂ p (SimpleClass.rep (e 3))
local notation "y" => pivotalDimension ℂ r (SimpleClass.rep (f 3))
include h hp

theorem pivotal_parameter : ∃ q : ℂ, IsPrimitiveRoot q 7 ∧ x = 1 + q + q⁻¹ :=
  parameter_of_cubic (pivotal_dimensions h p hp).2.2

include k hr

theorem pivotal_global_iff :
    TensorCategory.globalDim ℂ C = TensorCategory.globalDim ℂ D ↔ x = y := by
  rw [pivotal_global h p hp,pivotal_global k r hr,
    mul_right_inj' (by norm_num : (7:ℂ) ≠ 0)]
  exact ⟨cubic_inj (pivotal_dimensions h p hp).2.2 (pivotal_dimensions k r hr).2.2,
    fun a => congrArg (· ^ 2) a⟩

theorem parameter_iff {q z : ℂ} (nq : q ≠ 0) (nz : z ≠ 0)
    (a : x = 1 + q + q⁻¹) (b : y = 1 + z + z⁻¹) :
    TensorCategory.globalDim ℂ C = TensorCategory.globalDim ℂ D ↔ q = z ∨ q = z⁻¹ := by
  rw [pivotal_global_iff h k p hp r hr,a,b,add_assoc,add_assoc,add_right_inj,
    add_inv_eq_add_inv_iff nq nz]

end CatLib.AdjointThreeFour
