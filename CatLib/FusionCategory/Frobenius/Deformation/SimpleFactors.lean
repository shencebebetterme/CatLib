/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:53:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.DeterminantFibers

/-! # Reduction to a trace test in ranks at least three

The original adic representation may be nonsemisimple. An arithmetic
test is needed only on simple constituents over the algebraic closure,
with finite determinant and a determinant-one comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Module IsLocalRing Filter Topology
variable {G R K D : Type} [TopologicalSpace G] [CommRing R] [IsLocalRing R]
    [Field K] [Fintype D] [DecidableEq D]
    {f g : G → K}
variable [Group G] {L : MRep G D R} {ι : R →+* K}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
open Binary
variable {ℓ : ℕ} [Fact ℓ.Prime] [IsAlgClosed K] [Algebra (ZMod ℓ) K]
    {α : G →* G} {j : Words →* G} {U : Matrix D D R}

include ℓ in
theorem Binary.peripheral.finite_scalar {χ : Words →* K} (a : peripheral χ) :
    (range χ).Finite := by
  let m := algebraMap K (End K K)
  apply Set.Finite.of_finite_image (f := m) _ m.injective.injOn
  rw [← range_comp]
  exact low_rank (ℓ := ℓ) (m.toMonoidHom.comp χ) (a.map _) (by simp)

variable [IsNoetherianRing R]

include ℓ in
theorem Coefficients.finite_det [FiniteDimensional K V] (a : Coefficients (scalar ι L) ρ)
    (t : Adic L) (d : DenseRange j) (e : Binary.peripheral ((scalar ι L).comp j)) :
    (range (LinearMap.det.comp ρ)).Finite :=
  finite_of_dense d (a.det_closed t) (Binary.peripheral.finite_scalar (ℓ := ℓ)
    ((a.peripheral e).map LinearMap.det))

variable [IsAdicComplete (maximalIdeal R) R] [CharP K ℓ]

theorem simple_factors (i : Injective ι) (t : Adic L) (d : DenseRange j)
    (o : Surjective α) (w : CuspPowers j α) (u : Intertwines (L.comp α) L U)
    (test : ∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (π : Representation K G W), 3 ≤ finrank K W → Coefficients (scalar ι L) π →
      π.IsIrreducible → (range (LinearMap.det.comp π)).Finite → peripheral (π.comp j) →
      ∀ n : ℕ, 0 < n → ∀ S : End K W, IsUnit S → LinearMap.det S = 1 →
      (∀ g, S * π g = π (Pencil.power α n g) * S) →
      ∀ g, IsIntegral (ZMod ℓ) (LinearMap.trace K W (π g))) : (range L).Finite := by
  apply finite_of_dense d t.fiber
  apply Set.Finite.of_finite_image (f := ι.mapMatrix) _ (Matrix.map_injective i).injOn
  rw [← range_comp]
  let m := (LinearMap.toMatrixAlgEquiv' (n := D) (R := K)).symm
  apply Set.Finite.of_finite_image (f := m) _ m.injective.injOn
  rw [← range_comp]
  have v : Intertwines ((scalar ι L).comp α) (scalar ι L) (ι.mapMatrix U) := u.map ι
  have e := w.peripheral (ℓ := ℓ) v
  refine (Coefficients.frame (scalar ι L)).finite (ℓ := ℓ) (j := j) ?_
  intro W _ _ _ π r s
  by_cases h : finrank K W ≤ 2
  · exact low_rank (ℓ := ℓ) _ (r.peripheral e) h
  obtain ⟨n,p,T,y,b⟩ := r.periodic s v o
  obtain ⟨S,x,z,a⟩ := normalize_det (by omega : 0 < finrank K W) y b
  exact finite_of_algebraic s (test W π (by omega) r s (r.finite_det (ℓ := ℓ) t d e)
    (r.peripheral e) n p S x z a) j

end CatLib.Frobenius.Deformation
