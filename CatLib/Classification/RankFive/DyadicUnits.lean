/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:44:06 +08:00
-/
module

public import CatLib.Classification.RankFive.DyadicCharacters

/-! # Separation by the units of a character order

This replaces the conductor and discriminant step in the quintic
descent of S. Palcoux, *Grothendieck rings of rank 5*, §6.4.
When Frobenius acts nontrivially, its orbit already separates all five
rows. Otherwise it fixes the values of every integral combination of
columns. Each unit must reduce to one, so a codegree which is a sum of
five unit evaluations remains nonzero. Orthogonality then separates the
rows even when the entries of individual columns are nonunits.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.IntegralCharacterTable
open Matrix NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 610000

variable {K : IntermediateField ℚ ℂ} {A : Matrix (Fin 5) (Fin 5) ℂ}
    {M : Fin 5 → Fin 5 → Fin 5 → ℤ} (a : IntegralCharacterTable K A M)

private theorem frobenius_combination {F : Type*} [Field F] [CharP F 2]
    (r : Fin 5 → F) (fixed : ∀ j, r j ^ 2 = r j) (v : Fin 5 → ℤ) :
    (∑ j, (v j : F) * r j) ^ 2 = ∑ j, (v j : F) * r j := by
  rw [← frobenius_def]
  simp only [map_sum,map_mul,map_intCast,frobenius_def,fixed]

theorem separated_of_unit_sum
    (action : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5),
      π^5 = 1 ∧ ∀ i j, σ (A i j) = A (π i) j)
    (units : ∀ i, ∃ v w : Fin 5 → Fin 5 → ℤ,
      (∀ k, (∑ j, (v k j : ℂ) * A i j) * (∑ j, (w k j : ℂ) * A i j) = 1) ∧
      (∑ k, ∑ j, (v k j : ℂ) * A i j) = ∑ j, A i j ^ 2) :
    a.Separated := by
  intro F _ _ ρ σ frob
  obtain ⟨π,power,act⟩ := action σ
  let T := a.integerTable
  let U := ρ.mapMatrix T
  refine dyadic_rows_injective_of_fixed (by decide) U π power
    (fun i j => (frob (T i j) (T (π i) j) (act i j)).symm) fun fixed => ?_
  let φ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective φ := K.val.injective.comp RingOfIntegers.coe_injective
  have value (i j) : φ (T i j) = A i j := rfl
  have alive (i) : ∑ j, U i j ^ 2 = 1 := by
    obtain ⟨v,w,inv,sum⟩ := units i
    let eval (z : Fin 5 → ℤ) := ∑ j, (z j : 𝓞 K) * T i j
    have unit (k) : IsUnit (eval (v k)) :=
      IsUnit.of_mul_eq_one (eval (w k)) (inj (by
        simp only [eval,map_sum,map_mul,map_intCast,value,map_one,inv]))
    have total : (∑ k, eval (v k)) = ∑ j, T i j ^ 2 := by
      apply inj
      simp only [eval,map_sum,map_mul,map_intCast,value,map_pow,sum]
    have one (k) : ρ (eval (v k)) = 1 := by
      apply (IsIdempotentElem.iff_eq_zero_or_one.mp ?_).resolve_left ((unit k).map ρ).ne_zero
      rw [isIdempotentElem_iff,← sq]
      simpa only [eval,map_sum,map_mul,map_intCast] using!
        frobenius_combination (U i) (fixed i) (v k)
    have five : (5 : F) = 1 := by
      have two : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
      linear_combination 2 * two
    change ∑ j, ρ (T i j) ^ 2 = 1
    simp only [← map_pow,← map_sum,← total]
    rw [map_sum]
    simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    norm_num
    exact five
  intro i j eq
  by_contra ne
  have h : ∑ k, U i k * U j k = 0 := (a.reduce ρ).2.2 i j ne
  rw [← eq] at h
  exact one_ne_zero ((alive i).symm.trans (by simpa only [sq] using h))

end CatLib.RankFive.IntegralCharacterTable
