/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:56:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricLifts
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Geometric points in the normalization in a separable closure

Over a normal domain the absolute Galois group of the function field
acts transitively on lifts of a field-valued point.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

abbrev Sep (R : Type) [CommRing R] [IsDomain R] := SeparableClosure (FractionRing R)
abbrev LiftRing (R : Type) [CommRing R] [IsDomain R] := integralClosure R (Sep R)
abbrev Deck (R : Type) [CommRing R] [IsDomain R] := Gal(Sep R / FractionRing R)

variable {R F : Type} [CommRing R] [IsDomain R] [Field F]

theorem generic_locally_constant {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (x : L) :
    IsLocallyConstant (fun g : Gal(L/K) => g x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have u : Continuous (fun h : Gal(L/K) => g⁻¹ * h) := continuous_const.mul continuous_id
  have m : g⁻¹ * g ∈ MulAction.stabilizer Gal(L/K) x := by
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [(u.tendsto g).eventually_mem
    ((stabilizer_isOpen_of_isIntegral x).mem_nhds m)] with h e
  change g⁻¹ (h x) = x at e
  exact (g.symm_apply_eq.mp e)

theorem deck_locally_constant (x : LiftRing R) : IsLocallyConstant fun g : Deck R => g • x := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (generic_locally_constant (K := FractionRing R) x.val) g] with h e
  exact Subtype.ext e

theorem lift_injective (R : Type) [CommRing R] [IsDomain R] :
    Function.Injective (algebraMap R (LiftRing R)) := by
  intro x y e
  have k : algebraMap R (Sep R) x = algebraMap R (Sep R) y := congrArg Subtype.val e
  rw [IsScalarTower.algebraMap_apply R (FractionRing R) (Sep R) x,
    IsScalarTower.algebraMap_apply R (FractionRing R) (Sep R) y] at k
  exact IsFractionRing.injective R (FractionRing R) ((algebraMap _ _).injective k)

theorem deck_base (g : Deck R) (x : R) :
    g • algebraMap R (LiftRing R) x = algebraMap R (LiftRing R) x := by
  apply Subtype.ext
  change g (algebraMap R (Sep R) x) = algebraMap R (Sep R) x
  rw [IsScalarTower.algebraMap_apply R (FractionRing R) (Sep R),g.commutes]

theorem lifts_exist [IsAlgClosed F] (x : R →+* F) :
    ∃ y : LiftRing R →+* F, ∀ r, y (algebraMap R _ r) = x r :=
  extend_to_integral (lift_injective R) x

theorem deck_invariant [IsIntegrallyClosed R] (a : LiftRing R) (h : ∀ g : Deck R, g • a = a) :
    ∃ x, algebraMap R (LiftRing R) x = a := by
  obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := FractionRing R) a.val).mpr (fun g => congrArg Subtype.val (h g))
  have i : IsIntegral R a.val := a.property
  rw [← hb,isIntegral_algebraMap_iff,IsIntegrallyClosedIn.isIntegral_iff] at i
  obtain ⟨x,rfl⟩ := i
  refine ⟨x,Subtype.ext ?_⟩
  change algebraMap R (Sep R) x = _
  rw [IsScalarTower.algebraMap_apply R (FractionRing R) (Sep R),hb]

theorem lifts_conjugate [IsIntegrallyClosed R] (f u : LiftRing R →+* F)
    (agree : ∀ x, f (algebraMap R _ x) = u (algebraMap R _ x)) :
    ∃ g : Deck R, ∀ a, u (g • a) = f a := by
  apply conjugate_lifts deck_locally_constant f u
  intro s hs
  obtain ⟨x,rfl⟩ := deck_invariant s hs
  exact agree x

end CatLib.Frobenius.External.Companion.Affine
