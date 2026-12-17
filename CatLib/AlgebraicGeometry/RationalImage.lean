/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:36:02 +08:00
-/
module

public import CatLib.AlgebraicGeometry.CommonPoint
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Rational points in affine images

Over an algebraically closed field, every nonempty locally closed subset
of an affine scheme of finite type contains a rational point. Applying this
to the fiber of `Spec B → Spec A` over `ker x` lifts `x : A →ₐ[k] k` to a
rational point of `Spec B` whenever that fiber is nonempty. The base algebra
`A` need not be of finite type.

See the Stacks Project, Tags 005U and 00FV, for Jacobson spaces and the
Nullstellensatz.
-/

@[expose] public section
namespace CatLib.Affine

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- A `k`-valued point is determined by its kernel. Inclusion of kernels
already implies equality, since `a - x(a)` lies in `ker x`. -/
theorem point_eq_of_ker_le {x y : A →ₐ[k] k} (h : RingHom.ker x ≤ RingHom.ker y) :
    x = y := by
  ext a
  have ha : a - algebraMap k A (x a) ∈ RingHom.ker x := by
    rw [RingHom.mem_ker, map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self]
  have he := RingHom.mem_ker.mp (h ha)
  rw [map_sub, y.commutes, Algebra.algebraMap_self_apply] at he
  exact (sub_eq_zero.mp he).symm

variable [IsAlgClosed k] [Algebra.FiniteType k B]

variable (k) in
/-- Each maximal ideal of a finite type algebra over `k` is the kernel
of a `k`-point, obtained from the residue field `B ⧸ m`. -/
theorem exists_point_of_isMaximal (m : Ideal B) (hm : m.IsMaximal) :
    ∃ y : B →ₐ[k] k, RingHom.ker y = m := by
  let := Ideal.Quotient.field m
  obtain ⟨u⟩ := exists_point k (B ⧸ m)
  refine ⟨u.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext b
  change u (Ideal.Quotient.mk m b) = 0 ↔ b ∈ m
  have hu : Function.Injective u := u.injective
  rw [← map_zero u, hu.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (k) in
/-- Every nonempty locally closed subset of `Spec B` contains a point
`ker y` with `y : B →ₐ[k] k`. -/
theorem exists_point_of_nonempty_locallyClosed (U : Set (PrimeSpectrum B))
    (ho : IsLocallyClosed U) (hne : U.Nonempty) :
    ∃ y : B →ₐ[k] k, (⟨RingHom.ker y, RingHom.ker_isPrime _⟩ : PrimeSpectrum B) ∈ U := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨p, hp, hc⟩ := nonempty_inter_closedPoints hne ho
  obtain ⟨y, hy⟩ := exists_point_of_isMaximal k p.asIdeal
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hc)
  have eq : (⟨RingHom.ker y, RingHom.ker_isPrime _⟩ : PrimeSpectrum B) = p :=
    PrimeSpectrum.ext hy
  exact ⟨y, eq.symm ▸ hp⟩

variable (k) in
/-- The `k`-points of `Spec B` meet every nonempty open subset. -/
theorem exists_point_of_nonempty_open (U : Set (PrimeSpectrum B))
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y : B →ₐ[k] k, (⟨RingHom.ker y, RingHom.ker_isPrime _⟩ : PrimeSpectrum B) ∈ U :=
  exists_point_of_nonempty_locallyClosed k U ho.isLocallyClosed hne

/-- A rational point in the image of `Spec B → Spec A` lifts to a
rational point of `Spec B`, with equality of the original algebra maps. -/
theorem exists_lift_of_mem_range_comap (f : A →ₐ[k] B) (x : A →ₐ[k] k)
    (h : (⟨RingHom.ker x, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap f.toRingHom)) :
    ∃ y : B →ₐ[k] k, y.comp f = x := by
  let q : PrimeSpectrum A := ⟨RingHom.ker x, RingHom.ker_isPrime _⟩
  have hc : IsClosed {q} := by
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr
    exact RingHom.ker_isMaximal_of_surjective x fun c =>
      ⟨algebraMap k A c, x.commutes c⟩
  obtain ⟨p, hp⟩ := h
  obtain ⟨y, hy⟩ := exists_point_of_nonempty_locallyClosed k _
    (hc.preimage (PrimeSpectrum.continuous_comap f.toRingHom)).isLocallyClosed ⟨p, hp⟩
  have he : (RingHom.ker y).comap f = RingHom.ker x :=
    congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp hy)
  exact ⟨y, point_eq_of_ker_le ((AlgHom.comap_ker y f).symm.trans he).le⟩

end CatLib.Affine
