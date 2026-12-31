/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:52:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.BoundedFunctions

/-! # Closed trace and determinant fibers on all subquotients

The scalar extension may be arbitrarily large. No continuous splitting
of the ambient representation is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {G R K D : Type} [TopologicalSpace G] [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [Fintype D] [DecidableEq D]
    {f g : G → K}
variable [Group G] {L : MRep G D R} {ι : R →+* K}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : Representation K G V}

theorem Adic.fiber [IsAdicComplete (maximalIdeal R) R] (h : Adic L) (M : Matrix D D R) :
    IsClosed {g | L g = M} := by
  apply isClosed_iff_frequently.mpr
  intro x u
  apply all_matrices
  intro n
  obtain ⟨y,m,e⟩ := (u.and_eventually (h n x)).exists
  exact e.symm.trans (congrArg (level R n).mapMatrix (show L y = M from m))

theorem Adic.entry (h : Adic L) (i j : D) :
    Bounded R (fun g => Deformation.scalar (algebraMap R K) L g i j) := by
  refine ⟨1,by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _,
    fun x => Submodule.mem_one.mpr ⟨L x i j,rfl⟩,fun n x => ?_⟩
  filter_upwards [h n x] with y a
  have t : L y i j - L x i j ∈ maximalIdeal R ^ n :=
    Ideal.Quotient.eq.mp (Matrix.ext_iff.mpr a i j)
  rw [scalar_apply,scalar_apply,← map_sub,Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem_smul t (Submodule.mem_one.mpr ⟨1,map_one _⟩)

theorem Adic.linear (h : Adic L) (p : Matrix D D K →ₗ[K] K) :
    Bounded R (fun g => p (Deformation.scalar (algebraMap R K) L g)) := by
  have w (M : Matrix D D K) : p M = ∑ i, ∑ j, M i j * p (Matrix.single i j 1) := by
    conv => lhs; rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simpa [Matrix.smul_single] using p.map_smul (M i j) (Matrix.single i j 1)
  rw [funext fun x => w (Deformation.scalar (algebraMap R K) L x)]
  exact Bounded.sum _ fun i => Bounded.sum _ fun j =>
    (h.entry i j).mul (Bounded.constant R _)

theorem Coefficients.linear (h : Adic L) (a : Coefficients (Deformation.scalar (algebraMap R K) L) ρ)
    (p : End K V →ₗ[K] K) : Bounded R (fun g => p (ρ g)) := by
  obtain ⟨q,e⟩ := a
  simpa only [LinearMap.comp_apply,e] using h.linear (p.comp q)

variable [FiniteDimensional K V]

theorem Coefficients.det (h : Adic L) (a : Coefficients (Deformation.scalar (algebraMap R K) L) ρ) :
    Bounded R (fun g => LinearMap.det (ρ g)) := by
  let b := finBasis K V
  let e := LinearMap.toMatrix b b
  have t (i j) : Bounded R (fun g => e (ρ g) i j) := by
    let p : End K V →ₗ[K] K := {
      toFun M := e M i j
      map_add' x y := by simp
      map_smul' x y := by simp }
    exact a.linear h p
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply,Units.smul_def,
    ← Int.cast_smul_eq_zsmul K,smul_eq_mul]
  exact Bounded.sum _ fun s => (Bounded.constant R _).mul (Bounded.prod _ fun i => t (s i) i)

variable [IsNoetherianRing R]

omit [Algebra R K] in
theorem Coefficients.det_closed (h : Adic L) (a : Coefficients (scalar ι L) ρ) (d : K) :
    IsClosed {g | LinearMap.det (ρ g) = d} := by
  let := ι.toAlgebra
  exact Bounded.closed (a.det h) d

omit [Algebra R K] [FiniteDimensional K V] in
theorem Coefficients.trace_closed (h : Adic L) (a : Coefficients (scalar ι L) ρ) (d : K) :
    IsClosed {g | LinearMap.trace K V (ρ g) = d} := by
  let := ι.toAlgebra
  exact Bounded.closed (a.linear h (LinearMap.trace K V)) d

end CatLib.Frobenius.Deformation
