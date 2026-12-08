module

public import CatLib.NumberTheory.QuadraticCharacterConductor
public import papers.Rank4.QuadraticIntegerCoordinates

/-! # The discriminant divisor in the quadratic specialization of Lemma 3.6 -/
@[expose] public section
namespace Papers.Rank4.QuadraticConductor
open CatLib ZMod

/-- The conductor of the even quadratic character acting on √m is divisible
by the positive fundamental discriminant of its quadratic field. -/
theorem fundamentalDiscriminant_dvd_character_conductor {N m : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (quad : χ.IsQuadratic) (even : χ.Even)
    (sf : Squarefree m) (_large : 1<m)
    (action : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ u : (ZMod N)ˣ,
      σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N) ∧ σ (Real.sqrt m:ℂ)=χ u*(Real.sqrt m:ℂ)) :
    fundamentalDiscriminant m ∣ χ.conductor := by
  obtain ⟨⟨k,hk⟩,mod4⟩ := QuadraticCharacter.quadratic_conductor_arithmetic sf χ quad even action
  have sqfree : ¬4∣m := fun h => (Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two) h
  apply Int.natCast_dvd_natCast.mp
  unfold fundamentalDiscriminant
  split_ifs with odd
  · exact ⟨k^2,hk⟩
  · have ke : k%2=0 := by
      by_contra ne
      have rem : k%4=1 ∨ k%4=3 := by omega
      have residues : k^2%4=1 := by
        rw [pow_two,Int.mul_emod];rcases rem with h|h <;> rw [h] <;> decide
      rw [hk,Int.mul_emod,residues,mul_one,Int.emod_emod] at mod4
      omega
    refine ⟨(k/2)^2,?_⟩
    rw [hk];push_cast
    have eq : k=2*(k/2) := by omega
    linear_combination (m:ℤ)*(k+2*(k/2))*eq

end Papers.Rank4.QuadraticConductor
