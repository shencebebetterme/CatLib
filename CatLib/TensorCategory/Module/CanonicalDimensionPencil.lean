/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:02:14 +08:00
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.CategoryTheory.Linear.Basic

/-! # Simultaneous invertibility in two linear families

In a finite-dimensional algebra over an infinite field, one can choose a
single scalar away from the spectra of two elements and their reciprocals.
We use this for the cup and for multiplication after a Frobenius coproduct.
-/

@[expose] public section
namespace CatLib.CanonicalAlgebra

open CategoryTheory

private theorem finite_spectrum (k : Type*) [Field k] {B : Type*} [Ring B] [Algebra k B]
    [FiniteDimensional k B] (b : B) : (spectrum k b).Finite := by
  apply (Module.End.finite_spectrum (Algebra.lmul k B b)).subset
  intro r hr hu
  apply hr
  change IsUnit (algebraMap k (Module.End k B) r - Algebra.lmul k B b) at hu
  apply (Algebra.lmul_isUnit_iff (R := k)).mp
  rw [map_sub, (Algebra.lmul k B).commutes]
  exact hu

/-- Both pencils can be made invertible at the same parameter. -/
theorem exists_isUnit_pencil (k : Type*) [Field k] [Infinite k]
    {B : Type*} [Ring B] [Algebra k B] [FiniteDimensional k B] (a b : B) :
    ∃ t : k, IsUnit (a + t • (1 : B)) ∧ IsUnit (1 + t • b) := by
  classical
  let bad := (spectrum k (-a) ∪ Inv.inv '' spectrum k (-b)) ∪ {0}
  have fin : bad.Finite := ((finite_spectrum k (-a)).union ((finite_spectrum k (-b)).image _)).union
    (Set.finite_singleton _)
  obtain ⟨t, ht⟩ := fin.exists_notMem
  have nz : t ≠ 0 := fun eq => ht (Or.inr eq)
  have good₁ : t ∉ spectrum k (-a) := fun h => ht (Or.inl (Or.inl h))
  have good₂ : t⁻¹ ∉ spectrum k (-b) := fun h => ht (Or.inl (Or.inr ⟨_,h,inv_inv _⟩))
  have u := not_not.mp good₁
  have v := not_not.mp good₂
  change IsUnit (algebraMap k B t - -a) at u
  change IsUnit (algebraMap k B t⁻¹ - -b) at v
  rw [sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] at u v
  refine ⟨t, (add_comm (t • (1 : B)) a) ▸ u, ?_⟩
  have w := v.smul (Units.mk0 t nz)
  change IsUnit (t • (t⁻¹ • (1 : B) + b)) at w
  simpa [smul_add, smul_smul, nz] using w

/-- Endomorphism version of simultaneous invertibility. -/
theorem exists_isIso_pencil (k : Type*) [Field k] [Infinite k] {E : Type*} [Category* E]
    [Preadditive E] [Linear k E] {A : E} [FiniteDimensional k (A ⟶ A)] (a b : A ⟶ A) :
    ∃ t : k, IsIso (a + t • 𝟙 A) ∧ IsIso (𝟙 A + t • b) := by
  let : FiniteDimensional k (End A) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨t,ha,hb⟩ := exists_isUnit_pencil k (End.of a) (End.of b)
  exact ⟨t, (isUnit_iff_isIso _).mp ha, (isUnit_iff_isIso _).mp hb⟩

end CatLib.CanonicalAlgebra
