/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:14:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineSpecialization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.FiniteType

/-! # Surjectivity at the generic point

Two lifts of the generic point to a normal algebraic extension are
conjugate by a field automorphism. Consequently the generic-point
map onto each unramified quotient is surjective.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension

variable {R K L A : Type} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [Normal K L] [Group A]
  {P : NormalExtension R} {π : P.G →* A}

theorem conjugate_generic (P : NormalExtension R) (K : Type) [Field K]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Normal K L]
    (y z : P.S →+* L)
    (hy : ∀ r, y (algebraMap R _ r) = algebraMap K L (algebraMap R K r))
    (hz : ∀ r, z (algebraMap R _ r) = algebraMap K L (algebraMap R K r)) :
    ∃ g : Gal(L/K), ∀ s, g (y s) = z s := by
  let M := FractionRing P.S
  let j : R →+* M := (algebraMap P.S M).comp (algebraMap R P.S)
  have hj : Function.Injective j := (IsFractionRing.injective P.S M).comp P.injective
  let i : K →+* M := IsFractionRing.lift hj
  let := i.toAlgebra
  have extend (f : P.S →+* L)
      (e : ∀ r, f (algebraMap R _ r) = algebraMap K L (algebraMap R K r)) :
      ∃ φ : M →ₐ[K] L, ∀ s, φ (algebraMap P.S M s) = f s := by
    have inj : Function.Injective f := by
      apply (RingHom.injective_iff_ker_eq_bot f).mpr
      apply Ideal.eq_bot_of_under_eq_bot (R := R)
      apply (Submodule.eq_bot_iff _).mpr
      intro r hr
      rw [Ideal.mem_under, RingHom.mem_ker, e] at hr
      exact (map_eq_zero_iff _ (IsFractionRing.injective R K)).mp
        ((map_eq_zero_iff _ (algebraMap K L).injective).mp hr)
    let ψ : M →+* L := IsFractionRing.lift inj
    have eq : ψ.comp i = algebraMap K L := by
      apply IsFractionRing.ringHom_ext (A := R)
      intro r
      rw [RingHom.comp_apply,show i (algebraMap R K r) = j r from
        IsFractionRing.lift_algebraMap hj r]
      exact (IsFractionRing.lift_algebraMap inj _).trans (e r)
    exact ⟨⟨ψ,DFunLike.congr_fun eq⟩,IsFractionRing.lift_algebraMap inj⟩
  obtain ⟨φ,e⟩ := extend y hy
  obtain ⟨ψ,f⟩ := extend z hz
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K M L := .of_algebraMap_eq fun x => (φ.commutes x).symm
  let g := ψ.liftNormal L
  refine ⟨AlgEquiv.ofBijective g (AlgHom.normal_bijective K L L g),fun s => ?_⟩
  rw [← e,← f]
  exact ψ.liftNormal_commutes L _

theorem Specialization.surjective [TopologicalSpace A] {D : R}
    (T : Specialization π (algebraMap R K) L)
    (u : P.Unramified D π) (hD : D ≠ 0) (onto : Function.Surjective π) :
    Function.Surjective T.map := by
  have nz : T.point (algebraMap R _ D) ≠ 0 := by
    rw [T.above]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hD)
  intro x
  obtain ⟨a,rfl⟩ := onto x
  let z := T.point.comp (MulSemiringAction.toRingHom P.G P.S a)
  obtain ⟨g,e⟩ := P.conjugate_generic K T.point z T.above
    (fun r => (congrArg T.point (P.base a r)).trans (T.above r))
  obtain ⟨b,h,f⟩ := T.lift g
  exact ⟨g,h.symm.trans (u.eq nz fun s => (f s).trans (e s))⟩

theorem Unramified.generic_surjection [TopologicalSpace A] {D : R}
    (u : P.Unramified D π) (c : Continuous π) (onto : Function.Surjective π) (nz : D ≠ 0) :
    ∃ T : Specialization π (algebraMap R (FractionRing R)) (AlgebraicClosure (FractionRing R)),
      Function.Surjective T.map := by
  obtain ⟨T⟩ := u.specialize c (algebraMap R (FractionRing R))
    ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr nz)
    (AlgebraicClosure (FractionRing R))
  exact ⟨T,T.surjective u nz onto⟩

end NormalExtension

theorem normal_open {k J : Type} [Field k] [Finite J] {D : MvPolynomial J k} (nz : D ≠ 0) :
    Algebra.FiniteType k (MvPolynomial J k) ∧ IsIntegrallyClosed (Localization.Away D) :=
  ⟨inferInstance,isIntegrallyClosed_of_isLocalization (Localization.Away D)
    (Submonoid.powers D) (powers_le_nonZeroDivisors_of_noZeroDivisors nz)⟩
end CatLib.Frobenius.External.Companion.Affine
