/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:16:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.BoundedEigenpowers
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Integrality of determinant-one normalizers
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
variable [Group G] {L : MRep G D R} {ι : R →+* K}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
variable [FiniteDimensional K V] [IsAlgClosed K]

open Polynomial

omit [IsLocalRing R] in
theorem integral_end_of_eigenvalues [Algebra R (End K V)] [IsScalarTower R K (End K V)]
    (T : End K V) (h : ∀ x, T.HasEigenvalue x → IsIntegral R x) :
    IsIntegral R T := by
  let O := integralClosure R K
  let i := algebraMap O K
  have m : T.charpoly ∈ liftsRing i := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic T)]
    apply Subring.multiset_prod_mem
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hp
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← End.hasEigenvalue_iff_isRoot_charpoly] at hx
    exact (liftsRing i).sub_mem ((lifts_iff_liftsRing _ _).mp (X_mem_lifts i))
      ((lifts_iff_liftsRing _ _).mp (C_mem_lifts i ⟨x,h _ hx⟩))
  obtain ⟨p,t⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr m)
  let _ := Algebra.restrictScalars O K (End K V)
  have : IsScalarTower O K (End K V) := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower R O (End K V) := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply R K (End K V) x
  refine isIntegral_trans (A := O) T ⟨p,monic_of_injective (f := i) Subtype.val_injective ?_,?_⟩
  · rw [t]; exact LinearMap.charpoly_monic T
  change aeval T p = 0
  rw [← aeval_map_algebraMap K]
  exact (congrArg (aeval T) t).trans (LinearMap.aeval_self_charpoly T)

theorem Coefficients.integral_normalizer [IsNoetherianRing R]
    [Algebra R (End K V)] [IsScalarTower R K (End K V)]
    (t : Adic L) (c : Coefficients (scalar (algebraMap R K) L) ρ)
    (s : ρ.IsIrreducible) {T : (End K V)ˣ} (d : LinearMap.det T.val = 1)
    (a : ℕ → G → G) (h : ∀ i : ℕ, ActsAt a ρ i (T^i)) :
    IsIntegral R T.val :=
  integral_end_of_eigenvalues T.val fun _ hx => c.integral_eigenvalue t s d a h hx

end CatLib.Frobenius.Deformation
