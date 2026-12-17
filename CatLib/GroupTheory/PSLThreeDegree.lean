/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:47:45 +08:00
-/
module

public import CatLib.GroupTheory.PSLPrimeCriterion
public import CatLib.GroupTheory.HeisenbergDegree

/-! # A stronger index bound in prime characteristic

Three elementary shears exhibit the Heisenberg relations. Over a prime
field of order q the coset action therefore has degree at least q² for
every solvable subgroup of PSL₃. The same bound holds in higher dimension.
-/

public section
namespace CatLib.PSLPrime

open Module Subgroup
open scoped MatrixGroups commutatorElement

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] {n r : ℕ}

/-- Translations have order dividing the field cardinality. -/
theorem translation_pow (β : Basis (Fin n) F (Space F E r)) (a : E) :
    translation β a ^ Nat.card F = 1 := by
  let := Fintype.ofFinite F
  have pow (m : ℕ) : translation β a ^ m = translation β (m • a) := by
    induction m with
    | zero => simp [translation_zero]
    | succ m ih => rw [pow_succ, ih, succ_nsmul, translation_add]
  rw [pow, Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul F, FiniteField.cast_card_eq_zero,
    zero_smul, translation_zero]

/-- The commutator of the two shears centralizes the first one. -/
theorem translation_central (β : Basis (Fin n) F (Space F E r)) {a : E}
    {l : E →ₗ[F] F} (ha : l a = 0) :
    Commute (translation β a) ⁅translation β a, opposite β l⁆ := by
  apply act_injective β
  rw [commutatorElement_def, translation_inv, opposite_inv]
  simp only [map_mul, translation, opposite, act_matrixOf]
  apply LinearMap.ext
  intro x
  simp [upper, lower, ha, add_smul]
  abel

/-- The index of any solvable subgroup of PSLₙ over a prime field
is at least q² in dimensions n ≥ 3. -/
theorem prime_field_degree (hn : 3 ≤ n) (hq : (Nat.card F).Prime)
    (J : Subgroup PSL(n,F)) (sol : Group.IsSolvable J) : Nat.card F ^ 2 ≤ J.index := by
  have : Fact (Nat.card F).Prime := ⟨hq⟩
  obtain ⟨E,_,_,_,_,dim,_⟩ := exists_extension F (show 0 < 2 by decide)
  let β := spaceBasis F E dim (show 2 < n from hn)
  let π := QuotientGroup.mk' (center SL(n,F))
  obtain ⟨u,v,l,hu,hv,_,move⟩ :=
    translation_generators β (finBasisOfFinrankEq F E dim) (by decide)
  obtain ⟨x,hx⟩ := move J sol
  have ab : Commute (translation β u) (translation β v) := by
    rw [Commute, SemiconjBy, ← translation_add, ← translation_add, add_comm]
  have ac := translation_central β hu
  have pow : ⁅translation β u, opposite β l⁆ ^ Nat.card F = 1 := by
    rw [ac.commutatorElement_pow_left, translation_pow, commutatorElement_one_left]
  exact HeisenbergDegree.card_ge
    (a := π (translation β u)) (b := π (translation β v))
    (c := π ⁅translation β u, opposite β l⁆)
    (by rw [← map_pow, translation_pow, map_one])
    (by rw [← map_pow, translation_pow, map_one])
    (by rw [← map_pow, pow, map_one])
    (ab.map π) (ac.map π)
    (by rw [← map_commutatorElement, translation_commutator β hu hv]) hx

end CatLib.PSLPrime
