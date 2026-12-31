/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:21:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.FiniteSeries

/-! # A faithful representation over the power-series subring
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing PowerSeries Module Filter Topology
variable {k R I D : Type} [Field k] [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] [Algebra (PowerSeries k) R] (v : Basis I (PowerSeries k) R)

def entriesHom : R →ₐ[PowerSeries k] Matrix I I (PowerSeries k) :=
  (LinearMap.toMatrixAlgEquiv v).toAlgHom.comp (Algebra.lmul (PowerSeries k) R)

theorem entries_injective : Injective (entriesHom v) :=
  (LinearMap.toMatrixAlgEquiv v).injective.comp Algebra.lmul_injective

variable (D) in
def baseMatrix : Matrix D D R →+* Matrix (D × I) (D × I) (PowerSeries k) :=
  (Matrix.compRingEquiv D I (PowerSeries k)).toRingHom.comp (entriesHom v).toRingHom.mapMatrix

theorem restrict_injective : Injective (baseMatrix D v) := by
  intro M N e
  exact Matrix.ext fun i j => entries_injective v
    (Matrix.ext fun k l => Matrix.ext_iff.mpr e (i,k) (j,l))

theorem restrict_apply (M : Matrix D D R) (i j : D × I) :
    baseMatrix D v M i j = entriesHom v (M i.1 j.1) i.2 j.2 := rfl

theorem entries_bound [IsLocalRing R] {d : ℕ}
    (u : maximalIdeal R ^ d ≤ Ideal.span {algebraMap (PowerSeries k) R X})
    {x : R} {n : ℕ} (h : x ∈ maximalIdeal R ^ (d*n)) (i j : I) :
    entriesHom v x i j ∈ maximalIdeal (PowerSeries k) ^ n := by
  obtain ⟨y,rfl⟩ := series_bound u h
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,PowerSeries.maximalIdeal_eq_span_X,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

variable {G : Type} [Group G] [TopologicalSpace G] [IsLocalRing R] {L : MRep G D R}

def overSeries (L : MRep G D R) : MRep G (D × I) (PowerSeries k) :=
  (baseMatrix D v).toMonoidHom.comp L

theorem Adic.restrictScalars {d : ℕ} (u : maximalIdeal R ^ d ≤
    Ideal.span {algebraMap (PowerSeries k) R X}) (a : Adic L) : Adic (overSeries v L) := by
  intro n g
  filter_upwards [a.level_eq (d*n) g] with z e
  apply Matrix.ext
  intro i j
  apply Ideal.Quotient.eq.mpr
  change entriesHom v (L z i.1 j.1) i.2 j.2 - entriesHom v (L g i.1 j.1) i.2 j.2 ∈ _
  simpa only [map_sub, Matrix.sub_apply] using entries_bound v u (e i.1 j.1) i.2 j.2

end CatLib.Frobenius.Deformation
