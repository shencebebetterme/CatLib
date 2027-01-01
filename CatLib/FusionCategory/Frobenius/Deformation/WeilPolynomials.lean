/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:36:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.DeterminantAugmentation

/-! # One Frobenius polynomial for all arithmetic cuts
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
open Rational
variable {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}


namespace ArithmeticCuts
open Polynomial
variable {A : ThreePointSystem ℓ p k V ρ} (B : ArithmeticCuts A)
local notation "O" => seriesOrder ℓ
local notation "J" => Slots ℓ V

def operator (g : Rational.geometric k) (m : ℕ) : (Matrix J J O)ˣ :=
  B.basis.geo.toHomUnits g *
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (show IsUnit B.basis.turn.det from by rw [B.basis.normalized];exact isUnit_one)).unit ^ m

def polynomial (g : Rational.geometric k) (m : ℕ) : Polynomial O :=
  (X - C (B.operator g m).val.det) * ((B.operator g m)⁻¹).val.charpoly

theorem cut_operator (g : Rational.geometric k) (m : ℕ) (n : ℕ) :
    (seriesReduce ℓ n).mapMatrix (B.operator g m).val =
      B.rep n (includeGeo k g * A.lift^m) := by
  rw [operator,Units.val_mul,Units.val_pow_eq_pow_val,B.weil]
  rfl

theorem operator_val (g : Rational.geometric k) (m : ℕ) :
    (seriesOrder ℓ).val.toRingHom.mapMatrix (B.operator g m).val =
      LinearMap.toMatrixAlgEquiv B.basis.basis (A.transport g m).val := by
  rw [operator,Units.val_mul,Units.val_pow_eq_pow_val,MonoidHom.coe_toHomUnits,
    ThreePointSystem.transport,Units.val_mul,Units.val_pow_eq_pow_val,MonoidHom.coe_toHomUnits]
  change (seriesOrder ℓ).val.toRingHom.mapMatrix (B.basis.geo g * B.basis.turn ^ m) =
    LinearMap.toMatrixAlgEquiv _ (ρ g * A.S ^ m)
  rw [map_mul,map_pow,B.basis.geometric,B.basis.lift,map_mul,map_pow]

theorem polynomial_val (g : Rational.geometric k) (m : ℕ) :
    (B.polynomial g m).map (seriesOrder ℓ).val.toRingHom = (X - C (LinearMap.det (A.transport g m).val)) *
      ((A.transport g m)⁻¹).val.charpoly := by
  let T := A.transport g m
  let b := B.basis.basis
  have e : Units.map (seriesOrder ℓ).val.toRingHom.mapMatrix.toMonoidHom (B.operator g m) =
      Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom T := Units.ext (B.operator_val g m)
  have m1 : (seriesOrder ℓ).val.toRingHom.mapMatrix ((B.operator g m)⁻¹).val =
      LinearMap.toMatrix b b (T⁻¹).val :=
    congrArg Units.val (show Units.map (seriesOrder ℓ).val.toRingHom.mapMatrix.toMonoidHom (B.operator g m)⁻¹ =
      Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom T⁻¹ by rw [map_inv,map_inv,e])
  rw [polynomial,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    RingHom.map_det,B.operator_val,← Matrix.charpoly_map,← RingHom.mapMatrix_apply,m1,
    LinearMap.charpoly_toMatrix]
  rw [show (LinearMap.toMatrixAlgEquiv B.basis.basis (A.transport g m).val).det =
    LinearMap.det (A.transport g m).val from LinearMap.det_toMatrix b _]

theorem normalized_cut {d : ℕ} (e : J ⊕ Fin 1 ≃ Fin d)
    (g : Rational.geometric k) (m n : ℕ) :
    (normalizedRep (B.rep n) e (includeGeo k g * A.lift ^ m)⁻¹).charpoly =
      (B.polynomial g m).map (seriesReduce ℓ n) :=
  normalized_charpoly_map _ _ _ _ (B.cut_operator g m n)

end ArithmeticCuts

end CatLib.Frobenius.Deformation
