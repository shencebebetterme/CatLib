/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:45 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeCharacter
public import CatLib.Modular.WZW.Verlinde
public import CatLib.Modular.WZW.CartanFactor

/-! # The minuscule fusion rule

A translate of a shifted alcove label by a minuscule orbit stays in
the closed alcove. Simple walls annihilate the formal alternant. On
the upper wall its evaluation vanishes by the coroot period. Exactly
the interior translates survive, each with coefficient one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open LieTheory.Affine AlternatingFourier Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType) (k : ℕ)

/-- Character row attached to an arbitrary shifted lattice point. -/
def shiftedRow (z : t.levelForm.lattice) (b : Weight t k) : ℂ :=
  weylScale (t.LevelGroup k) t.positiveCount *
    evalWeight t.levelForm.form (t.shiftedLevel k) b.shifted (t.translatedSum 0 z) /
    t.normalizedS k (Weight.vacuum t k) b

theorem shiftedRow_shifted (a : Weight t k) :
    t.shiftedRow k a.shifted = t.characterBasis k a := by
  funext b
  rw [shiftedRow, eval_translatedSum, phase_zero, one_mul, characterBasis_apply, character_alcove]

/-- The alternating Fourier kernel for any shifted lattice point,
including a point on a wall or outside the dominant chamber. -/
theorem shiftedRow_kernel (z : t.levelForm.lattice) (b : Weight t k) :
    let F := t.levelForm
    let κ := t.shiftedLevel k
    letI := F.quotientAction κ
    let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
    let B := levelBicharacter F.form F.symmetric F.lattice κ
    t.shiftedRow k z b = weylScale (t.LevelGroup k) t.positiveCount *
      kernel B (sign (t.rootPairing ℝ)) (q b.shifted) (q z) /
        t.normalizedS k (Weight.vacuum t k) b := by
  let P := t.rootPairing ℝ
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  have inv := levelBicharacter_invariant F.form F.symmetric F.lattice κ
    (fun (_ : t.WeylGroup) _ => rfl) (fun w x y => F.invariant w x y)
  have e : evalWeight F.form κ b.shifted (t.translatedSum 0 z) =
      kernel B (sign P) (q z) (q b.shifted) := by
    rw [translatedSum, map_sum, kernel]
    apply Finset.sum_congr rfl
    intro w _
    rw [evalWeight, Finsupp.linearCombination_single, zero_add, smul_eq_mul]
    change _ * Complex.exp ((F.form b.shifted (w.val z) / κ : ℝ) *
      (2 * (Real.pi : ℂ) * Complex.I)) = _
    rw [F.symmetric.eq]
    rfl
  rw [shiftedRow, e, kernel_symmetric B (sign P) inv
    (levelBicharacter_symmetric F.form F.symmetric F.lattice κ) (weylSign_inv P)]

theorem shiftedRow_upper_wall (z : t.levelForm.lattice)
    (hz : (t.rootPairing ℝ).root' (t.base ℝ).highestRoot z = (t.shiftedLevel k : ℝ)) :
    t.shiftedRow k z = 0 := by
  let P := t.rootPairing ℝ
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let θ := (t.base ℝ).highestRoot
  let s : t.WeylGroup := ⟨P.coreflection θ, Subgroup.subset_closure (Set.mem_range_self θ)⟩
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  have fixed : s • q z = q z := by
    symm
    apply (F.period (t.base ℝ) κ z ⟨s.val z, F.stable s z⟩).mpr
    change (κ : ℝ)⁻¹ • (z.val - P.coreflection θ z.val) ∈ P.corootSpan ℤ
    rw [P.coreflection_apply, sub_sub_cancel, show P.root' θ z = (κ : ℝ) from hz,
      inv_smul_smul₀ (show (κ : ℝ) ≠ 0 by exact_mod_cast (t.shiftedLevel_pos k).ne')]
    exact Submodule.subset_span (Set.mem_range_self _)
  have inv := levelBicharacter_invariant F.form F.symmetric F.lattice κ
    (fun (_ : t.WeylGroup) _ => rfl) (fun w x y => F.invariant w x y)
  funext b
  rw [shiftedRow_kernel,
    kernel_eq_zero_of_stabilizer B (sign P) inv fixed (sign_reflection P θ),
    mul_zero, zero_div, Pi.zero_apply]

theorem shiftedRow_simple_wall (z : t.levelForm.lattice) (i : Fin t.rank)
    (hz : t.dynkinCoordinates z i = 0) : t.shiftedRow k z = 0 := by
  have h : (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) z = 0 := by
    apply (mul_eq_zero.mp (show (↑(t.lacing / t.d i) : ℝ) *
      (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) z = 0 from ?_)).resolve_left
      (by exact_mod_cast (t.corootScale_pos i).ne')
    rw [← levelForm_simple, t.levelForm.symmetric.eq, ← dynkinCoordinates_apply, hz, Int.cast_zero]
  funext b
  rw [shiftedRow, t.translatedSum_wall _ _ h, map_zero, mul_zero, zero_div, Pi.zero_apply]

/-- On the closed alcove the only nonzero coefficient is the one at
a matching shifted label. -/
theorem shiftedRow_repr (z : t.levelForm.lattice) (hz : ∀ i, 0 ≤ t.dynkinCoordinates z i)
    (hθ : (t.rootPairing ℝ).root' (t.base ℝ).highestRoot z ≤ (t.shiftedLevel k : ℝ))
    (c : Weight t k) :
    (t.characterBasis k).repr (t.shiftedRow k z) c = if z = c.shifted then 1 else 0 := by
  have hc := (t.interior_iff k c.shifted).mp (t.shiftedEquiv k c).property
  by_cases h : ∀ i, 0 < t.dynkinCoordinates z i
  · rcases hθ.eq_or_lt with e | lt
    · have ne : z ≠ c.shifted := by rintro rfl; exact hc.2.ne e
      rw [shiftedRow_upper_wall t k z e, map_zero, Finsupp.zero_apply, ite_eq_right ne]
    · obtain ⟨d,hd⟩ := (t.shiftedEquiv k).surjective ⟨z,(t.interior_iff k z).mpr ⟨h,lt⟩⟩
      have e : d.shifted = z := congrArg Subtype.val hd
      rw [← e, shiftedRow_shifted, Basis.repr_self, Finsupp.single_apply]
      simp [Weight.shifted_injective.eq_iff, eq_comm]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have ne : z ≠ c.shifted := by rintro rfl; exact (hc.1 i).not_ge hi
    rw [t.shiftedRow_simple_wall k z i (le_antisymm hi (hz i)), map_zero, Finsupp.zero_apply,
      ite_eq_right ne]

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} (a : Weight t k) (ha : a.IsMinuscule)

include ha in
theorem orbit_bound_coroot (x : a.Orbit) (i : (t.realisation ℝ).idx) :
    |t.levelForm.form x.val ((t.rootPairing ℝ).coroot i)| ≤ 1 := by
  rcases x with ⟨_,w,rfl⟩
  obtain ⟨w,rfl⟩ := t.weylEquiv.surjective w
  let y := (t.rootPairing ℝ).coroot i
  have e := t.levelForm.invariant (t.weylEquiv w) a.vector ((t.weylEquiv w)⁻¹.val y)
  rw [show (t.weylEquiv w).val ((t.weylEquiv w)⁻¹.val y) = y from
    (t.weylEquiv w).val.apply_symm_apply y] at e
  change |t.levelForm.form ((t.weylEquiv w).val a.vector) y| ≤ 1
  rw [e, ← map_inv, DynkinType.weylEquiv, weylCoweightEquiv_val,
    Subgroup.coe_inv, inv_inv, RootPairing.Equiv.coweightEquiv_apply]
  unfold y
  rw [RootPairing.Hom.coroot_coweightMap_apply]
  exact ha _

include ha in
theorem orbit_shift_repr (x : a.Orbit) (b c : Weight t k) :
    (t.characterBasis k).repr (t.shiftedRow k (x.val + b.shifted)) c =
      if x.val + b.shifted = c.shifted then 1 else 0 := by
  apply t.shiftedRow_repr
  · intro i
    rw [← t.dynkinCoordinates.symm_apply_apply x.val,
      ← t.dynkinCoordinates.symm_apply_apply b.shifted, ← t.lattice_add,
      Equiv.apply_symm_apply, Pi.add_apply, coordinates_shifted]
    have := a.orbit_bound ha x i
    omega
  · rw [Submodule.coe_add, map_add]
    have h := (abs_le.mp (a.orbit_bound_coroot ha x (t.base ℝ).highestRoot)).2
    rw [← t.levelForm.root_apply_of_length_two t.highestCoroot_norm] at h
    refine (add_le_add_left h _).trans ?_
    rw [t.highestRoot_apply]
    simp only [← t.dynkinCoordinates_apply, coordinates_shifted, Int.cast_add, Int.cast_natCast,
      Int.cast_one, mul_add, mul_one, Finset.sum_add_distrib]
    unfold DynkinType.shiftedLevel DynkinType.dualCoxeter
    have hb := b.property
    unfold DynkinType.level at hb
    push_cast
    have hn : (∑ i, (t.comark i : ℝ) * b.val i) ≤ k := by exact_mod_cast hb
    linarith

include ha in
/-- Multiplication by a minuscule character is translation by its orbit,
with zero terms on the walls. -/
theorem minuscule_character_product (b : Weight t k) :
    t.characterBasis k a * t.characterBasis k b =
      ∑ x : a.Orbit, t.shiftedRow k (x.val + b.shifted) := by
  funext c
  have e := t.character_of_weights k (I := a.Orbit) (a.minusculeModule ha).p a
    (a.minuscule_hasWeylCharacter ha) c
  change (∑ x : a.Orbit, t.phase k c (t.dynkinCoordinates.symm (t.dynkinCoordinates x.val))) =
    _ at e
  simp only [Equiv.symm_apply_apply] at e
  rw [Pi.mul_apply, t.characterBasis_apply, t.characterBasis_apply, ← e, t.character_alcove,
    ← mul_div_assoc, Finset.sum_mul, Finset.sum_apply]
  simp_rw [← t.eval_translatedSum k _ b c]
  rw [← Finset.mul_sum, ← map_sum, a.orbit_translatedSum b.shifted]
  simp only [DynkinType.shiftedRow, map_sum, Finset.mul_sum, Finset.sum_div]

include ha in
/-- The minuscule Pieri rule at finite level. Each translate still in the
alcove contributes once. This calculation uses only the WZW character basis. -/
theorem verlinde_minuscule (b c : Weight t k) :
    t.verlinde k a b c = if c.shifted - b.shifted ∈ Set.range a.translate then 1 else 0 := by
  rw [DynkinType.verlinde, a.minuscule_character_product ha, map_sum, Finsupp.finsetSum_apply]
  simp_rw [a.orbit_shift_repr ha]
  split
  · rename_i h
    let x : a.Orbit := ⟨_,h⟩
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact ite_eq_left (sub_add_cancel _ _)
    · intro y _ hy
      exact ite_eq_right (fun e => hy (Subtype.ext (eq_sub_iff_add_eq.mpr e)))
  · rename_i h
    apply Finset.sum_eq_zero
    intro y _
    apply ite_eq_right
    intro e
    have eq : y.val = c.shifted - b.shifted := eq_sub_iff_add_eq.mpr e
    exact h (eq ▸ y.property)

include ha in
theorem verlinde_minuscule_zero_or_one (b c : Weight t k) :
    t.verlinde k a b c = 0 ∨ t.verlinde k a b c = 1 := by
  rw [a.verlinde_minuscule ha]
  split <;> simp

include ha in
/-- When the sum itself is in the alcove its coefficient is one. -/
theorem verlinde_minuscule_top (b c : Weight t k) (h : a.val + b.val = c.val) :
    t.verlinde k a b c = 1 := by
  rw [a.verlinde_minuscule ha]
  apply ite_eq_left
  have e : c.vector = a.vector + b.vector := by
    rw [vector, vector, vector, ← t.lattice_add, ← h]
    congr 1
  rw [shifted_eq, shifted_eq, add_sub_add_right_eq_sub, e, add_sub_cancel_right]
  exact a.orbitTop.property

end Weight
end CatLib.WZW
