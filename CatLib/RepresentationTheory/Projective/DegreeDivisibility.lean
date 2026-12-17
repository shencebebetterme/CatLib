/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:45:00 +08:00
-/
module

public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A dimension criterion for simple algebras

Over an algebraically closed field a finite-dimensional simple algebra of
dimension `n²` acts only in dimensions divisible by `n`. Conversely, it
suffices that the dimension of the algebra divide the square of each
irreducible degree. This avoids needing Maschke's theorem for a restricted
multiplier.
-/

@[expose] public section
namespace CatLib.ProjectiveRep

open Module

set_option backward.isDefEq.respectTransparency false
universe u v w
variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- Jacobson density for an absolutely irreducible module. -/
theorem simple_lsmul_surjective [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] :
    Function.Surjective (Algebra.lsmul k k M : A →ₐ[k] End k M) := by
  intro f
  let g : End (End A M) M :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro a x
        obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 a
        exact map_smul f c x }
  have := Module.Finite.of_restrictScalars_finite k (End A M) M
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective g
  exact ⟨a, LinearMap.ext (fun x => LinearMap.congr_fun ha x)⟩

variable [FiniteDimensional k A]

/-- A simple algebra's dimension divides the square of the dimension of
every finite-dimensional module. -/
theorem finrank_dvd_degree_sq [IsSimpleRing A] (ρ : A →ₐ[k] End k M) :
    finrank k A ∣ finrank k M * finrank k M := by
  rcases subsingleton_or_nontrivial M with h|h
  · rw [show finrank k M = 0 from finrank_zero_of_subsingleton, zero_mul]
    exact dvd_zero _
  let := Module.compHom M ρ.toRingHom
  let : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun a x => by
    change ρ (algebraMap k A a) x = a • x
    rw [ρ.commutes]
    rfl
  let := IsArtinianRing.of_finite k A
  let := Module.Finite.of_restrictScalars_finite k A M
  obtain ⟨n, _, S, hs, ⟨e⟩⟩ := (IsSimpleRing.isIsotypic A M).linearEquiv_fun
  let : Nontrivial S := IsSimpleModule.nontrivial A S
  let : FiniteDimensional k S := inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
  let β : A →ₐ[k] End k S := Algebra.lsmul k k S
  have hβ : Function.Bijective β := ⟨RingHom.injective β.toRingHom, simple_lsmul_surjective k A S⟩
  have d : finrank k A = finrank k S * finrank k S := by
    rw [(AlgEquiv.ofBijective β hβ).toLinearEquiv.finrank_eq, finrank_linearMap]
  rw [d, (e.restrictScalars k).finrank_eq, finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)

/-- The converse can be checked just on the simple left ideals. -/
theorem isSimpleRing_of_dvd_degree_sq [Nontrivial A]
    (h : ∀ S : Ideal A, IsSimpleModule A S → finrank k A ∣ finrank k S * finrank k S) :
    IsSimpleRing A := by
  let := IsArtinianRing.of_finite k A
  obtain ⟨S, hs⟩ := IsAtomic.exists_atom (Ideal A)
  let : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hs
  let : Nontrivial S := IsSimpleModule.nontrivial A S
  let : FiniteDimensional k S := inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
  let β : A →ₐ[k] End k S := Algebra.lsmul k k S
  have surj : Function.Surjective β := simple_lsmul_surjective k A S
  have le : finrank k A ≤ finrank k (End k S) := by
    rw [finrank_linearMap]
    exact Nat.le_of_dvd (mul_pos finrank_pos finrank_pos) (h S inferInstance)
  have bij := OrzechProperty.bijective_of_surjective_of_finrank_le β.toLinearMap surj le
  let e := (AlgEquiv.ofBijective β bij).trans (LinearMap.toMatrixAlgEquiv (finBasis k S))
  let : NeZero (finrank k S) := ⟨finrank_pos.ne'⟩
  exact IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance

end CatLib.ProjectiveRep
