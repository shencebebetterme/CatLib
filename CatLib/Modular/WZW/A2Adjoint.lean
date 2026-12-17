/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:56:35 +08:00
-/
module

public import CatLib.Modular.WZW.Double

/-! # The adjoint character of A₂ at level three

The three positive roots have heights one, one and two. For the adjoint
weight the shifted point is `2ρ`, so the three cosine factors of the
Weyl denominator quotient determine the spectrum.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A2Adjoint
open scoped Classical

/-- The adjoint highest weight has both Dynkin labels equal to one. -/
def adjoint : Weight (.A 2) 3 := ⟨fun _ => 1, by decide⟩

theorem ne_vacuum : adjoint ≠ Weight.vacuum (.A 2) 3 := by decide

private abbrev T := DynkinType.A 2
local instance : ((DynkinType.A 2).rootPairing ℝ).IsIrreducible := (DynkinType.A 2).irreducible ℝ
local instance : Nonempty ((DynkinType.A 2).realisation ℝ).idx := (DynkinType.A 2).nonemptyIdx
local instance : Fintype (DynkinType.A 2).PositiveRoot := (DynkinType.A 2).positiveRootFintype

private def topRoot : T.PositiveRoot := ⟨T.highestIndex, (T.base ℝ).isPos_highestRoot⟩

private theorem height_top : (T.base ℝ).height T.highestIndex = 2 := by
  let b := T.base ℝ
  have e : (T.rootPairing ℝ).root T.highestIndex =
      ∑ j ∈ b.support, (1 : ℤ) • (T.rootPairing ℝ).root j := by
    rw [Finset.sum_subtype (p := (· ∈ b.support)) _ (by simp) (F := inferInstance),
      ← (T.simpleIndex ℝ).sum_comp, DynkinType.highestIndex, T.root_highestRoot]
    simp only [one_smul, T.simple_root]
    simpa [DynkinType.mark, DynkinType.comark, DynkinType.corootScale,
      DynkinType.lacing, DynkinType.d, T] using pi_eq_sum_univ' (fun _ : Fin 2 => (1 : ℝ))
  rw [RootPairing.Base.height_eq_sum e,
    Finset.sum_subtype (p := (· ∈ b.support)) _ (by simp) (F := inferInstance),
    ← (T.simpleIndex ℝ).sum_comp]
  simp [T, DynkinType.rank]

private theorem roots : (Finset.univ : Finset T.PositiveRoot) =
    {T.simplePositive 0, T.simplePositive 1, topRoot} := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h : i.val = T.highestIndex
  · exact Or.inr (Or.inr (Subtype.ext h))
  have hi : 0 < (T.base ℝ).height i := i.property
  have lt := (T.base ℝ).height_lt_height_highestRoot h
  rw [show (T.base ℝ).height (T.base ℝ).highestRoot = 2 from height_top] at lt
  have mem := (T.base ℝ).height_eq_one_iff.mp (show (T.base ℝ).height i = 1 by omega)
  obtain ⟨j,hj⟩ := (T.simpleIndex ℝ).surjective ⟨i, mem⟩
  have hval := congrArg Subtype.val hj.symm
  have eq : i = T.simplePositive j := Subtype.ext hval
  fin_cases j
  · exact Or.inl eq
  · exact Or.inr (Or.inl eq)

private theorem simple_ne_top (j : Fin T.rank) : T.simplePositive j ≠ topRoot := by
  intro e
  have hi := (T.base ℝ).height_eq_one_iff.mpr (T.simpleIndex ℝ j).property
  change (T.base ℝ).height (T.simplePositive j) = 1 at hi
  rw [e] at hi
  exact (by decide : (2 : ℤ) ≠ 1) (height_top.symm.trans hi)

private theorem root_prod (f : T.PositiveRoot → ℂ) :
    ∏ i, f i = f (T.simplePositive 0) * (f (T.simplePositive 1) * f topRoot) := by
  have ne : T.simplePositive 0 ≠ T.simplePositive 1 := by
    intro e
    have ev := congrArg Subtype.val e
    exact zero_ne_one ((T.simpleIndex ℝ).injective (Subtype.ext ev))
  rw [roots, Finset.prod_insert (by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne, simple_ne_top 0⟩), Finset.prod_pair (simple_ne_top _)]

private theorem value_top (a : Weight T 3) :
    a.rootValue topRoot = ((a.val 0 : ℝ) + 1) + ((a.val 1 : ℝ) + 1) := by
  change (T.rootPairing ℝ).root' (T.base ℝ).highestRoot a.shifted = _
  rw [T.highestRoot_apply]
  simp only [← T.dynkinCoordinates_apply, a.coordinates_shifted, Int.cast_add,
    Int.cast_natCast, Int.cast_one]
  simp [T, DynkinType.rank, Fin.sum_univ_two, DynkinType.comark]

open Real

private def factor (n : ℕ) : ℂ := 2 * (cos (π * n / 6) : ℂ)

private theorem factor_values (x y : ℕ) (h : x + y ≤ 3) :
    let z := factor (x + 1) * (factor (y + 1) * factor (x + 1 + (y + 1)))
    z = 3 ∨ z = -1 ∨ z = 0 := by
  have f₁ : factor 1 = (√3 : ℝ) := by
    rw [factor, Nat.cast_one, mul_one, cos_pi_div_six]
    push_cast
    ring
  have f₂ : factor 2 = 1 := by
    rw [factor, show π * ↑(2 : ℕ) / 6 = π / 3 by push_cast; ring, cos_pi_div_three]
    norm_num
  have f₃ : factor 3 = 0 := by
    rw [factor, show π * ↑(3 : ℕ) / 6 = π / 2 by push_cast; ring, cos_pi_div_two]
    simp
  have f₄ : factor 4 = -1 := by
    rw [factor, show π * ↑(4 : ℕ) / 6 = π - π / 3 by push_cast; ring,
      cos_pi_sub, cos_pi_div_three]
    norm_num
  have f₅ : factor 5 = -(√3 : ℝ) := by
    rw [factor, show π * ↑(5 : ℕ) / 6 = π - π / 6 by push_cast; ring,
      cos_pi_sub, cos_pi_div_six]
    push_cast
    ring
  have sq : (↑(√3 : ℝ) : ℂ) * (↑(√3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  dsimp only
  by_cases hx : x + 1 = 3
  · exact Or.inr (Or.inr (by rw [hx, f₃, zero_mul]))
  by_cases hy : y + 1 = 3
  · exact Or.inr (Or.inr (by rw [hy, f₃, zero_mul, mul_zero]))
  by_cases hz : x + 1 + (y + 1) = 3
  · exact Or.inr (Or.inr (by rw [hz, f₃, mul_zero, mul_zero]))
  have hxy : x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 1 ∨ x = 3 ∧ y = 0 ∨ x = 0 ∧ y = 3 := by omega
  rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [f₁, f₂, f₄, f₅, sq]

/-- The adjoint character takes only the three values `3, -1, 0` on
the regular level-three spectrum. -/
theorem values (a : Weight (.A 2) 3) :
    let z := (DynkinType.A 2).normalizedS 3 adjoint a /
      (DynkinType.A 2).normalizedS 3 (Weight.vacuum (.A 2) 3) a
    z = 3 ∨ z = -1 ∨ z = 0 := by
  have h : a.val 0 + a.val 1 ≤ 3 := by
    simpa [DynkinType.level, DynkinType.rank, DynkinType.comark, Fin.sum_univ_two] using a.property
  rw [T.normalizedS_double 3 adjoint a (fun _ => rfl), root_prod, value_top,
    Weight.rootValue_simple, Weight.rootValue_simple]
  have hf := factor_values (a.val 0) (a.val 1) h
  norm_num [factor, DynkinType.d, DynkinType.lacing, DynkinType.shiftedLevel,
    DynkinType.dualCoxeter_A, T] at hf ⊢
  exact hf

end CatLib.WZW.A2Adjoint
