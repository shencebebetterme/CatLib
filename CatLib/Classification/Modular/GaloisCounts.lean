/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:25:57 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisBijection
public import CatLib.Classification.Modular.GaloisClasses
public import CatLib.Classification.Modular.GaloisFamilies

/-! # Galois classes of modular categories and realizable matrices through rank five

Orbit sizes refer to equivalence classes before taking scalar
conjugation. Ribbon equivalence is exactly simultaneous equivalence of
the realizable S and inverse-twist matrices in these ranks. Their
quotients by scalar conjugation are again in bijection.
-/

@[expose] public section
noncomputable section
namespace CatLib
universe u
variable {n : ℕ}

namespace ModularRankModel

/-- Conjugacy of an actual ribbon theory is the same as conjugacy
of its realizable matrix class in these ranks. -/
def galoisMatrixEquiv (hi : n ≤ 5) :
    GaloisClasses.{u} n ≃ RealizedMatrices.GaloisClasses n :=
  Quotient.congr (matrixClassesEquiv hi) (matrixClassesEquiv_orbit hi)

end ModularRankModel

namespace LowRankModular
open ModularRankModel

theorem galois_orbit_sizes (lo : 1 ≤ n) (hi : n ≤ 5) :
    OrbitSizes (BraidedOrbit.{u} n) (orbitSizes n).1 ∧
      OrbitSizes (RibbonOrbit.{u} n) (orbitSizes n).2 := by
  by_cases h : n = 1
  · subst n
    exact one_orbits
  obtain ⟨b,r⟩ := orbits_two_to_five (by omega) hi
  exact ⟨OrbitSizes.congr (braidedClassesResize n) braided_orbit_resize b,
    OrbitSizes.congr (classesResize n) ribbon_orbit_resize r⟩

theorem matrix_orbit_sizes (lo : 1 ≤ n) (hi : n ≤ 5) :
    OrbitSizes (RealizedMatrices.GaloisOrbit n) (orbitSizes n).2 :=
  ModularRankModel.matrix_orbit_sizes hi (galois_orbit_sizes.{1} lo hi).2

/-- Numbers of orbits on the braided and ribbon classes, in that order. -/
def galoisCounts (n : ℕ) : ℕ × ℕ :=
  (Nat.card (GaloisBraidedClasses.{u} n),Nat.card (GaloisClasses.{u} n))

theorem galoisCounts_eq (lo : 1 ≤ n) (hi : n ≤ 5) :
    galoisCounts.{u} n = ((orbitSizes n).1.card,(orbitSizes n).2.card) :=
  Prod.ext (galois_orbit_sizes.{u} lo hi).1.card_quotient
    (galois_orbit_sizes.{u} lo hi).2.card_quotient

theorem exact_galois_counts :
    galoisCounts.{u} 1 = (1,1) ∧ galoisCounts.{u} 2 = (2,3) ∧
    galoisCounts.{u} 3 = (3,4) ∧ galoisCounts.{u} 4 = (10,19) ∧
    galoisCounts.{u} 5 = (4,5) := by
  simp only [galoisCounts_eq (n := 1) (by decide) (by decide),
    galoisCounts_eq (n := 2) (by decide) (by decide),
    galoisCounts_eq (n := 3) (by decide) (by decide),
    galoisCounts_eq (n := 4) (by decide) (by decide),
    galoisCounts_eq (n := 5) (by decide) (by decide)]
  decide +kernel

end LowRankModular

namespace RealizedMatrices
open LowRankModular

theorem card_galois_classes (lo : 1 ≤ n) (hi : n ≤ 5) :
    Nat.card (GaloisClasses n) = (orbitSizes n).2.card :=
  (matrix_orbit_sizes lo hi).card_quotient

/-- Exact counts of simultaneous Galois and relabeling orbits.
A single automorphism must transport S and T together. -/
theorem exact_galois_counts :
    Nat.card (GaloisClasses 1) = 1 ∧ Nat.card (GaloisClasses 2) = 3 ∧
    Nat.card (GaloisClasses 3) = 4 ∧ Nat.card (GaloisClasses 4) = 19 ∧
    Nat.card (GaloisClasses 5) = 5 :=
  ⟨card_galois_classes (by decide) (by decide),card_galois_classes (by decide) (by decide),
   card_galois_classes (by decide) (by decide),card_galois_classes (by decide) (by decide),
   card_galois_classes (by decide) (by decide)⟩

end RealizedMatrices
end CatLib
