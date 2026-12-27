/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:44:28 +08:00
-/
module

public import CatLib.Modular.LinearLiftLattice
public import CatLib.CommutativeAlgebra.PrincipalBounds
public import CatLib.RepresentationTheory.CyclotomicReduction
public import CatLib.NumberTheory.IntegralAway

/-! # Free channel lattices at prime-power levels

A power of the level clears every coordinate of the finitely many
translates. The unique prime over the level is principal. Its powers
give upper and lower bounds for the lattice and hence a global basis.
-/

public section
open Module NumberField Matrix Submodule
open scoped Classical MatrixGroups

namespace CatLib
variable {H ι : Type*} [Group H] [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ}
    (π : H →* GL ι K)

theorem channel_basis_mem (i : ι) : Pi.basisFun K ι i ∈ channelLattice π :=
  subset_span ⟨(1,i),by simp⟩

theorem channel_denominator {m : ℕ}
    (hi : ∀ g i j, IsIntegral ℤ ((m : ℂ) * (π g i j : ℂ))) :
    ∀ x ∈ channelLattice π, (m : 𝓞 K) • x ∈ span (𝓞 K) (Set.range (Pi.basisFun K ι)) := by
  intro x hx
  unfold channelLattice MonoidHom.orbitSpan at hx
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨⟨g,j⟩,rfl⟩ := hx
    apply ((Pi.basisFun K ι).mem_span_iff_repr_mem (𝓞 K) _).mpr
    intro i
    have h : IsIntegral ℤ ((m : K) * (π g i j)) := by
      apply (isIntegral_algebraMap_iff (B := ℂ)).mp
      rw [map_mul, map_natCast]
      exact hi g i j
    refine ⟨⟨_,h⟩,?_⟩
    simp [Pi.basisFun_apply, Algebra.smul_def]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact smul_mem _ a hx

variable [NumberField K] [Finite H] {p a : ℕ} [Fact p.Prime]
    [hc : IsCyclotomicExtension {p ^ (a + 1)} ℚ K]

/-- The prime-power bound gives a global basis without a principal
ideal domain assumption on the cyclotomic integers. -/
theorem channelLattice_basis_of_integralAway
    (hi : ∀ g i j, (π g i j : ℂ) ∈ integralAway (p ^ (a + 1))) :
    Nonempty (Basis ι (𝓞 K) (channelLattice π)) := by
  let z := hc.zeta_spec
  have hz := z.zeta_sub_one_prime
  have he := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p a z
  rw [Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.span_singleton_pow] at he
  have hdiv : (p : 𝓞 K) ∣ (z.toInteger - 1) ^ finrank ℚ K := by
    rw [← Ideal.mem_span_singleton, he]
    exact Ideal.mem_span_singleton_self _
  let E (x : H × ι × ι) : ℂ := π x.1 x.2.1 x.2.2
  obtain ⟨m,hm⟩ := uniform_power_of_finite_integralAway (Set.finite_range E)
    (N := p ^ (a + 1)) (by rintro _ ⟨v,rfl⟩; exact hi _ _ _)
  have hd : ∀ g i j, IsIntegral ℤ ((((p ^ (a + 1)) ^ m : ℕ) : ℂ) * (π g i j : ℂ)) := by
    intro g i j
    rw [Nat.cast_pow]
    exact hm _ ⟨(g,i,j),rfl⟩
  have := IsTorsionFree.trans_faithfulSMul (𝓞 K) K (ι → K)
  refine basis_of_denominator ((Pi.basisFun K ι).linearIndependent.restrict_scalars' (𝓞 K))
    (channel_basis_mem π) (channel_denominator π hd)
    (N := finrank ℚ K * (a + 1) * m) ?_ hz.ne_zero ?_
  · rw [Nat.cast_pow, Nat.cast_pow, pow_mul, pow_mul]
    exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd hdiv _) _
  · exact Ideal.isMaximal_of_isPrime_of_ne_bot _ (IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot p a z)

end CatLib
