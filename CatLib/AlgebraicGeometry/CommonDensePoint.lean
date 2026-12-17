/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:49:16 +08:00
-/
module

public import CatLib.AlgebraicGeometry.GenericInterior
public import CatLib.AlgebraicGeometry.RationalImage
public import Mathlib.Algebra.Algebra.Prod

/-! # Rational points common to two dense images

A dominant map of affine schemes of finite type hits every minimal prime.
The constructibility argument then gives an open neighborhood there.
This version of the common-point lemma allows reducible and nonreduced
schemes, which arise naturally from spaces of tensor isomorphisms.
-/

@[expose] public section
namespace CatLib.Affine
open PrimeSpectrum

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- The image contains a neighborhood of every generic point. -/
theorem interior_of_nil_kernel (f : A →ₐ[k] B)
    (hf : ∀ x, f x = 0 → IsNilpotent x) (I : Ideal A) (hI : I ∈ minimalPrimes A) :
    (⟨I,hI.1.1⟩ : PrimeSpectrum A) ∈ interior (Set.range (comap f.toRingHom)) := by
  have dense : DenseRange (comap f.toRingHom) :=
    (denseRange_comap_iff_ker_le_nilRadical _).mpr fun x hx =>
      mem_nilradical.mpr (hf x (RingHom.mem_ker.mp hx))
  let := Algebra.FiniteType.isNoetherianRing k A
  have ft : f.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A)
    erw [f.comp_algebraMap, RingHom.finiteType_algebraMap]
    infer_instance
  exact mem_interior_range_comap_of_finitePresentation
    (RingHom.FinitePresentation.of_finiteType.mp ft) hI
    ((denseRange_comap_iff_minimalPrimes _).mp dense I hI)

variable [IsAlgClosed k]

/-- Two dominant maps of affine schemes of finite type intersect on
rational points, provided the common target is nonempty. -/
theorem common_point_of_nil_kernel [Nontrivial A] (f g : A →ₐ[k] B)
    (hf : ∀ x, f x = 0 → IsNilpotent x) (hg : ∀ x, g x = 0 → IsNilpotent x) :
    ∃ x y : B →ₐ[k] k, x.comp f = y.comp g := by
  obtain ⟨I,hI⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top : (⊥ : Ideal A) ≠ ⊤)
  obtain ⟨a,ha,hb⟩ := exists_point_of_nonempty_open k _
    (isOpen_interior.inter isOpen_interior)
    ⟨_,interior_of_nil_kernel f hf I hI,interior_of_nil_kernel g hg I hI⟩
  obtain ⟨x,hx⟩ := exists_lift_of_mem_range_comap f a (interior_subset ha)
  obtain ⟨y,hy⟩ := exists_lift_of_mem_range_comap g a (interior_subset hb)
  exact ⟨x,y,hx.trans hy.symm⟩

variable {R : Type*} [Ring R] [Algebra k R] [Algebra.FiniteType k R]

/-- A possibly noncommutative source works as well if the maps have
the same nilpotent preimages. Pass to their joint image first. -/
theorem common_point_of_same_nilpotents [Nontrivial B] (f g : R →ₐ[k] B)
    (he : ∀ x, IsNilpotent (f x) ↔ IsNilpotent (g x)) :
    ∃ x y : B →ₐ[k] k, x.comp f = y.comp g := by
  let h := f.prod g
  let S := h.range
  have : Algebra.FiniteType k S := Algebra.FiniteType.of_surjective
    h.rangeRestrict h.rangeRestrict_surjective
  let p : S →ₐ[k] B := (AlgHom.fst k B B).comp S.val
  let q : S →ₐ[k] B := (AlgHom.snd k B B).comp S.val
  have nil (z : S) (hp : IsNilpotent (p z)) (hq : IsNilpotent (q z)) : IsNilpotent z := by
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p (z^(m+n)) = 0
      rw [map_pow,pow_add,hm,zero_mul]
    · change q (z^(m+n)) = 0
      rw [map_pow,pow_add,hn,mul_zero]
  have eq (z : S) : IsNilpotent (p z) ↔ IsNilpotent (q z) := by
    obtain ⟨v,rfl⟩ := h.rangeRestrict_surjective z
    exact he v
  obtain ⟨x,y,e⟩ := common_point_of_nil_kernel p q
    (fun z hz => nil z (hz.symm ▸ IsNilpotent.zero) ((eq z).mp (hz.symm ▸ IsNilpotent.zero)))
    (fun z hz => nil z ((eq z).mpr (hz.symm ▸ IsNilpotent.zero)) (hz.symm ▸ IsNilpotent.zero))
  exact ⟨x,y,congrArg (fun a => a.comp h.rangeRestrict) e⟩

end CatLib.Affine
