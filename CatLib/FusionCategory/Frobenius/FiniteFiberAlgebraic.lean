/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:09:02 +08:00
-/
module

public import CatLib.AlgebraicGeometry.CommonDensePoint
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-! # Coordinates with finite fibers

An additional regular function taking only finitely many values over
each rational point of the base is algebraic over the base. Otherwise
the image contains an open set in the affine line over that base, and
a single rational fiber already contains a cofinite set of values.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Affine Polynomial PrimeSpectrum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k A B : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

theorem principal_lifts [IsDomain A] (f : A →ₐ[k] B) (hf : Function.Injective f) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : A →ₐ[k] k, x a ≠ 0 → ∃ y : B →ₐ[k] k, y.comp f = x := by
  have hm : (⊥ : Ideal A) ∈ minimalPrimes A := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact Set.mem_singleton _
  have h := interior_of_nil_kernel f (fun x hx =>
    (hf (hx.trans (map_zero f).symm)).symm ▸ IsNilpotent.zero) _ hm
  obtain ⟨_,⟨a,rfl⟩,ha,hs⟩ := isTopologicalBasis_basic_opens.isOpen_iff.mp isOpen_interior _ h
  refine ⟨a,ha,fun x hx => exists_lift_of_mem_range_comap f x ?_⟩
  exact interior_subset (hs hx)

theorem algebraic_of_finite_fibers [IsDomain A] (f : A →ₐ[k] B) (z : B)
    (h : ∀ x : A →ₐ[k] k, {u | ∃ y : B →ₐ[k] k, y.comp f = x ∧ y z = u}.Finite) :
    letI := f.toRingHom.toAlgebra
    IsAlgebraic A z := by
  let : Algebra A B := f.toRingHom.toAlgebra
  by_contra ht
  have hi : Function.Injective (aevalTower f z) := transcendental_iff_injective.mp ht
  obtain ⟨p,hp,hl⟩ := principal_lifts _ hi
  let i := p.natDegree
  have hi : p.coeff i ≠ 0 := leadingCoeff_ne_zero.mpr hp
  obtain ⟨x,hx⟩ := exists_point_of_nonempty_open k _ (basicOpen (p.coeff i)).isOpen
    ⟨⟨⊥,Ideal.isPrime_bot⟩,hi⟩
  have hh : p.map x.toRingHom = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (h x).infinite_compl.mono ?_
    intro a ha
    rw [Set.mem_ofPred_eq, eval_zero, eval_map]
    by_contra ne
    obtain ⟨y,hy⟩ := hl (aevalTower x a) ne
    apply ha
    refine ⟨y, ?_, ?_⟩
    · ext b
      simpa only [AlgHom.comp_apply, aevalTower_C] using DFunLike.congr_fun hy (C b)
    · simpa only [AlgHom.comp_apply, aevalTower_X] using DFunLike.congr_fun hy X
  apply hx
  change x (p.coeff i) = 0
  change x.toRingHom _ = _
  rw [← coeff_map, hh, coeff_zero]

variable {D : Type*} [CommRing D] [Algebra k D] [IsDomain B]

/-- Over a common base, specializing a parametrization with finite
fibers cannot add equations if no base equation was added. -/
theorem finite_fiber_kernel (r : A →ₐ[k] D) (f g : D →ₐ[k] B)
    (h : ∀ x : A →ₐ[k] k,
      {u | ∃ y : B →ₐ[k] k, (y.comp f).comp r = x ∧ y.comp f = u}.Finite)
    (hk : RingHom.ker f ≤ RingHom.ker g)
    (hb : RingHom.ker (f.comp r) = RingHom.ker (g.comp r)) :
    RingHom.ker f = RingHom.ker g := by
  let R := (f.comp r).range
  have : Algebra.FiniteType k R := Algebra.FiniteType.of_surjective
    (f.comp r).rangeRestrict (f.comp r).rangeRestrict_surjective
  apply le_antisymm hk
  intro d hd
  change g d = 0 at hd
  change f d = 0
  by_contra ne
  have ha : IsAlgebraic R (f d) := by
    apply algebraic_of_finite_fibers R.val
    intro x
    let p := (f.comp r).rangeRestrict
    apply ((h (x.comp p)).image (fun u => u d)).subset
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y.comp f, ⟨y, by rw [← hy]; rfl, rfl⟩, rfl⟩
  obtain ⟨z,hz,a,han,he⟩ := ha.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
  let S : Subalgebra R B :=
    { f.range.toSubsemiring with
      algebraMap_mem' := fun b => by
        obtain ⟨x,hx⟩ := b.property
        exact ⟨r x,hx⟩ }
  have hs : Algebra.adjoin R {f d} ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (show f d ∈ S from ⟨d,rfl⟩))
  obtain ⟨u,hu⟩ := (show z ∈ f.range from hs hz)
  change f u = z at hu
  obtain ⟨x,hx⟩ := a.property
  have heq : d * u - r x ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_mul, hu, he]
    exact sub_eq_zero.mpr hx.symm
  have eq := RingHom.mem_ker.mp (hk heq)
  rw [map_sub, map_mul, hd, zero_mul, zero_sub, neg_eq_zero] at eq
  have h0 : x ∈ RingHom.ker (f.comp r) := by rw [hb]; exact eq
  exact han (Subtype.ext (hx.symm.trans (RingHom.mem_ker.mp h0)))

theorem common_point_of_finite_fibers (r : A →ₐ[k] D) (f g : D →ₐ[k] B)
    (h : ∀ x : A →ₐ[k] k,
      {u | ∃ y : B →ₐ[k] k, (y.comp f).comp r = x ∧ y.comp f = u}.Finite)
    (hk : RingHom.ker f ≤ RingHom.ker g)
    (hb : RingHom.ker (f.comp r) = RingHom.ker (g.comp r)) :
    ∃ x y : B →ₐ[k] k, x.comp f = y.comp g :=
  common_point_of_ker_eq f g (finite_fiber_kernel r f g h hk hb)

end CatLib.Frobenius
