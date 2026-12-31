/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:39:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedFractions

/-! # Extending families of evaluations to a finite field extension -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open MvPolynomial
variable {J k T N S G : Type} [Field k] [CommRing T] [Field N] [CommRing S]
    [Algebra k N] [Group G] {j : T →+* N} {ψ : T →+* S}

theorem Fractions.extend (fr : Fractions j) (inj : Injective j)
    (units : ∀ x ≠ 0, IsUnit (ψ x)) : ∃ φ : N →+* S, ∀ x, φ (j x) = ψ x := by
  let _ := j.toAlgebra
  have : FaithfulSMul T N := (faithfulSMul_iff_algebraMap_injective T N).mpr inj
  have := Module.nontrivial T N
  have : IsFractionRing T N := IsFractionRing.of_field (R := T) (K := N) fun x => by
    obtain ⟨a,b,n,e⟩ := fr x
    exact ⟨a,b,(eq_div_iff n).mpr e⟩
  have m (y : nonZeroDivisors T) : IsUnit (ψ y.val) := units _ (nonZeroDivisors.ne_zero y.2)
  exact ⟨IsLocalization.lift m,IsLocalization.lift_eq m⟩

theorem Fractions.generic [Finite G] (fr : Fractions j) (inj : Injective j)
    {ρ : G →* RingAut N} {z : J → N} (gal : Over ρ (IntermediateField.adjoin k (range z)))
    (σ : G →* RingAut T) (equiv : ∀ g x, ρ g (j x) = j (σ g x))
    (r : MvPolynomial J k →+* T) (ar : ∀ b, j (r b) = aeval z b)
    (units : ∀ b ≠ 0, IsUnit (ψ (r b))) : ∃ φ : N →+* S, ∀ x, φ (j x) = ψ x := by
  let _ := Fintype.ofFinite G
  apply fr.extend inj
  intro x ne
  let a := ∏ g, σ g x
  have nz : j a ≠ 0 := by
    unfold a
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => by
      rw [← equiv]
      exact (map_ne_zero_iff _ (ρ g).injective).mpr ((map_ne_zero_iff _ inj).mpr ne)
  have mem : j a ∈ IntermediateField.adjoin k (range z) := by
    apply (gal.fixed _).mp
    intro g
    rw [equiv]
    apply congrArg j
    unfold a
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun b => by
      rw [← RingAut.mul_apply,← map_mul]; rfl
  obtain ⟨b,c,h⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).mp mem
  have u : aeval z c ≠ 0 := fun e => nz (by rw [h,e,div_zero])
  have l : b ≠ 0 := fun e => nz (by rw [h,e,map_zero,zero_div])
  have t : a * r c = r b := inj (by rw [map_mul,ar,ar,(eq_div_iff u).mp h])
  apply isUnit_of_dvd_unit _ (units b l)
  rw [← t]
  apply map_dvd
  apply dvd_mul_of_dvd_left
  simpa using (Finset.dvd_prod_of_mem (fun g => σ g x) (Finset.mem_univ (1 : G)))

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
