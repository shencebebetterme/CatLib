/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:40:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.HomLengthBound
public import CatLib.TensorCategory.Classification
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # The factorial obstruction to faithful permutation actions (EGNO 9.11.6)

The endomorphism space of an object of composition length l has dimension at
most l². Exponential growth of tensor lengths is therefore incompatible with
injectivity of the permutation group algebra action in all degrees. In fact
every linear map from the group algebra in one suitably large degree has a
nonzero kernel. This needs neither semisimplicity nor rigidity of the category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Filter
open scoped Topology
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [Abelian C] [Linear k C]
    [LocallyFinite k C] [MonoidalCategory C]

/-- In some tensor degree no linear permutation-algebra action is injective.
The degree works for all proposed actions on the given X. -/
theorem HasSubexponentialGrowth.exists_degree_not_injective (h : HasSubexponentialGrowth C)
    (X : C) : ∃ n : ℕ, ∀ a : MonoidAlgebra k (Equiv.Perm (Fin n)) →ₗ[k]
      (tensorPowerObject X n ⟶ tensorPowerObject X n), ¬ Function.Injective a := by
  obtain ⟨b, pos, bound⟩ := h X
  have limit := (Real.summable_pow_div_factorial (b*b)).tendsto_atTop_zero
  have eventually := (tendsto_order.mp limit).2 1 zero_lt_one
  obtain ⟨n, hn⟩ := eventually.exists
  refine ⟨n, fun a inj => ?_⟩
  have smaller : (b*b)^n < (n.factorial : ℝ) := by
    simpa using (div_lt_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp hn
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) (tensorPowerObject X n)
  have size := s.finrank_hom_le k s
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have fact : Module.finrank k (MonoidAlgebra k (Equiv.Perm (Fin n))) = n.factorial := by
    rw [Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin n)) k), Nat.card_perm]
    simp
  rw [fact] at le
  have estimate : (n.factorial : ℝ) ≤ s.length * (s.length : ℝ) := by
    exact_mod_cast le.trans size
  rw [mul_pow] at smaller
  exact smaller.not_ge (estimate.trans (mul_le_mul (bound n s) (bound n s) (by positivity) (by positivity)))

/-- In characteristic zero an irreducible summand of the regular permutation
representation acts by zero. The summand is a simple left ideal of k[Sₙ]. -/
theorem HasSubexponentialGrowth.exists_annihilated_simple_ideal [CharZero k]
    (h : HasSubexponentialGrowth C) (X : C) :
    ∃ n : ℕ, ∀ a : MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k] End (tensorPowerObject X n),
      ∃ I : Ideal (MonoidAlgebra k (Equiv.Perm (Fin n))),
        IsSimpleModule (MonoidAlgebra k (Equiv.Perm (Fin n))) I ∧ ∀ y ∈ I, a y = 0 := by
  obtain ⟨n, noninjective⟩ := h.exists_degree_not_injective (k := k) X
  refine ⟨n, fun a => ?_⟩
  let G := Equiv.Perm (Fin n)
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let I := RingHom.ker a.toRingHom
  let f := (End.linearEquiv (R := k) (X := tensorPowerObject X n)).toLinearMap.comp a.toLinearMap
  have nz : I ≠ ⊥ := fun e => noninjective f ((End.linearEquiv (R := k) (X := tensorPowerObject X n)).injective.comp
    ((RingHom.injective_iff_ker_eq_bot a.toRingHom).mpr e))
  obtain ⟨S, inc, simple⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le I).resolve_left nz
  exact ⟨S, simple, fun y hy => inc hy⟩

end CatLib
