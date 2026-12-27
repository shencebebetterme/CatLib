/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1462.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section

/-! # Homology of nonnegative chain complexes of modules in a fixed degree -/

namespace CatLib

variable {k : Type*} [CommRing k]

/-- The cycles in degree `n` of a complex in non-negative degrees. -/
def degreeCycles {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module k (G i)]
    (dG : ∀ i, G (i + 1) →ₗ[k] G i) : ∀ n, Submodule k (G n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (dG n)

/-- Cycles modulo boundaries in degree `n`. -/
abbrev DegreeHomology {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module k (G i)]
    (dG : ∀ i, G (i + 1) →ₗ[k] G i) (n : ℕ) : Type _ :=
  degreeCycles dG n ⧸ (LinearMap.range (dG n)).comap (degreeCycles dG n).subtype

variable {G H : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module k (G i)]
  [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
  {dG : ∀ i, G (i + 1) →ₗ[k] G i} {dH : ∀ i, H (i + 1) →ₗ[k] H i}

/-- A chain map maps cycles to cycles. -/
theorem map_mem_degreeCycles (φ : ∀ i, G i →ₗ[k] H i)
    (comm : ∀ i x, φ i (dG i x) = dH i (φ (i + 1) x)) :
    ∀ n, ∀ x ∈ degreeCycles dG n, φ n x ∈ degreeCycles dH n
  | 0, _, _ => Submodule.mem_top
  | n + 1, x, hx => by
    rw [degreeCycles, LinearMap.mem_ker] at hx ⊢
    rw [← comm, hx, map_zero]

/-- A chain map that is bijective in homology, elementwise, gives an equivalence of homology. -/
theorem exists_degreeHomology_equiv (φ : ∀ i, G i →ₗ[k] H i)
    (comm : ∀ i x, φ i (dG i x) = dH i (φ (i + 1) x)) (n : ℕ)
    (hinj : ∀ x ∈ degreeCycles dG n, φ n x ∈ LinearMap.range (dH n) →
      x ∈ LinearMap.range (dG n))
    (hsurj : ∀ y ∈ degreeCycles dH n, ∃ x ∈ degreeCycles dG n,
      y - φ n x ∈ LinearMap.range (dH n)) :
    Nonempty (DegreeHomology dG n ≃ₗ[k] DegreeHomology dH n) := by
  let ψ : degreeCycles dG n →ₗ[k] DegreeHomology dH n := (Submodule.mkQ _).comp
    ((φ n).restrict fun x hx => map_mem_degreeCycles φ comm n x hx)
  have hψ : Function.Surjective ψ := fun q => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx, hxy⟩ := hsurj y hy
    refine ⟨⟨x, hx⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change φ n x - y ∈ LinearMap.range (dH n)
    rw [← neg_sub]
    exact Submodule.neg_mem _ hxy
  have hker : LinearMap.ker ψ =
      (LinearMap.range (dG n)).comap (degreeCycles dG n).subtype := by
    ext x
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.coe_restrict_apply]
    refine ⟨hinj x.1 x.2, ?_⟩
    rintro ⟨u, hu⟩
    exact ⟨φ (n + 1) u, by rw [← comm, hu]⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).symm.trans (ψ.quotKerEquivOfSurjective hψ)⟩

end CatLib



namespace CatLib

open CategoryTheory

universe w u

variable {k : Type u} [CommRing k] (K : ChainComplex (ModuleCat.{w} k) ℕ)

/-- The homology of a chain complex of modules is cycles modulo boundaries. -/
theorem exists_homologyIso_degreeHomology (n : ℕ) :
    Nonempty ((K.homology n : Type w) ≃ₗ[k]
      DegreeHomology (G := fun i => K.X i) (fun i => (K.d (i + 1) i).hom) n) := by
  cases n with
  | zero =>
    let S := K.sc' 1 0 0
    let Φ := (K.homologyIsoSc' 1 0 0 (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso
    have hg : LinearMap.ker S.g.hom = ⊤ := by
      rw [show S.g = 0 from K.shape 0 0 (by simp)]
      exact LinearMap.ker_zero
    refine ⟨Φ.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hg) ?_)⟩
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨S.moduleCatToCycles z, ⟨z, rfl⟩, Subtype.ext hz⟩
  | succ n =>
    let S := K.sc' (n + 2) (n + 1) n
    let Φ := (K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso
    refine ⟨Φ.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ ?_)⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩

end CatLib
