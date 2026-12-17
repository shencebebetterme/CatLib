/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:31:58 +08:00
-/
module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Integral specialization of a ring of functions

If an element has no inverse in a subring of a commutative ring, pass to
a prime quotient of the larger ring in which it still has no inverse in
the image of the smaller ring. A valuation ring then dominates that image
at a maximal ideal containing the element.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable {A : Type u} [CommRing A]

private def avoid (R : Subring A) (t : R) : Submonoid A where
  carrier := {z | ∃ x : R, z = 1 - t.val * x.val}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x+y-t*x*y, ?_⟩
    change _ = 1 - t.val * (x.val + y.val - t.val * x.val * y.val)
    ring

private theorem specialize_prime (R : Subring A) (t : R) (ht : ¬ IsUnit t) :
    ∃ P : Ideal A, P.IsPrime ∧ ∀ x : R, 1 - t.val * x.val ∉ P := by
  have hd : Disjoint ((⊥ : Ideal A) : Set A) (avoid R t : Set A) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨x, hx⟩
    rw [Ideal.mem_bot.mp hz] at hx
    exact ht (isUnit_iff_exists_inv.mpr ⟨x, Subtype.ext (sub_eq_zero.mp hx.symm).symm⟩)
  obtain ⟨P, hP, _, h⟩ := Ideal.exists_le_prime_disjoint ⊥ _ hd
  exact ⟨P, hP, fun x hx => Set.disjoint_left.mp h hx ⟨x, rfl⟩⟩

theorem valued_specialization (R : Subring A) (t : R) (ht : ¬ IsUnit t) :
    ∃ (L : Type u) (_ : Field L) (φ : A →+* L) (V : ValuationSubring L),
      (∀ x ∈ R, φ x ∈ V) ∧ φ t.val ∈ V.nonunits := by
  obtain ⟨P, hP, h⟩ := specialize_prime R t ht
  let L := FractionRing (A ⧸ P)
  let φ := (algebraMap (A ⧸ P) L).comp (Ideal.Quotient.mk P)
  let S := R.map φ
  let a : S := ⟨φ t.val, Subring.mem_map.mpr ⟨_, t.property, rfl⟩⟩
  have ha : Ideal.span ({a} : Set S) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨⟨z, hz⟩, he⟩
    obtain ⟨x, hx, rfl⟩ := Subring.mem_map.mp hz
    have hh : φ (1 - t.val * x) = 0 := by
      rw [map_sub, map_one, map_mul, sub_eq_zero]
      exact (congrArg Subtype.val he).symm
    apply h ⟨x, hx⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ P) L (hh.trans (map_zero _).symm))
  obtain ⟨V, hv, hn⟩ := Ideal.image_subset_nonunits_valuationSubring _ ha
  refine ⟨L, inferInstance, φ, V, fun x hx => hv (Subring.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
  exact hn ⟨a, Ideal.subset_span (Set.mem_singleton _), rfl⟩

end CatLib.Frobenius.Reynolds
