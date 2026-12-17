/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:26:34 +08:00
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import CatLib.AlgebraicGeometry.CommonPoint
public import Mathlib.RingTheory.FiniteType

/-! # Characters of algebras spanned by signed matrix coefficients

A coefficient has two parities, one for its source and one for its target.
Swapping two coefficients contributes the product of the two Koszul signs.
Coefficients of opposite source and target parities vanish on every simple
module, since they kill all their own sandwiches. Consequently the action
on every simple module has commutative image.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
variable {A : Type*} [Ring A]

/-- A homogeneous additive spanning family with the two Koszul signs. -/
structure SignedCoefficients (A : Type*) [Ring A] where
  part : Bool → Bool → Set A
  induction : ∀ P : A → Prop, (∀ i j x, x ∈ part i j → P x) →
    (∀ x y, P x → P y → P (x+y)) → ∀ x, P x
  swap : ∀ {i j p q : Bool} {x y : A}, x ∈ part i j → y ∈ part p q →
    x*y = if (i && p) = (j && q) then y*x else -(y*x)

namespace SignedCoefficients
variable (s : SignedCoefficients A) {i j : Bool} {x : A}
variable {k : Type*} [Field k] [NeZero (2 : k)] [Algebra k A]

include k in
theorem odd_square (hx : x ∈ s.part i j) (h : i ≠ j) : x*x = 0 := by
  have hneg := s.swap hx hx
  simp only [Bool.and_self, ite_eq_right h] at hneg
  have hz : (2 : k) • (x*x) = 0 := by rw [two_smul, ← sub_neg_eq_add, ← hneg, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (NeZero.ne _)

include k in
theorem odd_sandwich (hx : x ∈ s.part i j) (h : i ≠ j) (y : A) : x*y*x = 0 := by
  refine s.induction (fun z => x*z*x = 0) ?_ ?_ y
  · intro p q z hz
    rw [s.swap hx hz]
    split <;> simp [mul_assoc, s.odd_square (k := k) hx h]
  · intro u v hu hv
    rw [mul_add, add_mul, hu, hv, add_zero]

variable (M : Type*) [AddCommGroup M] [Module A M] [IsSimpleModule A M]

include k in
theorem odd_annihilates (hx : x ∈ s.part i j) (h : i ≠ j) (u : M) : x • u = 0 := by
  by_contra hn
  obtain ⟨b,hb⟩ := IsSimpleModule.toSpanSingleton_surjective A hn u
  change b • x • u = u at hb
  exact hn (calc
    x • u = x • b • x • u := congrArg (x • ·) hb.symm
    _ = 0 := by rw [← mul_smul, ← mul_smul, s.odd_sandwich (k := k) hx h, zero_smul])

include s k in
theorem commute_on_simple (u v : A) (w : M) : (u*v) • w = (v*u) • w := by
  refine s.induction (fun x => (x*v) • w = (v*x) • w) ?_ ?_ u
  · intro i j x hx
    refine s.induction (fun y => (x*y) • w = (y*x) • w) ?_ ?_ v
    · intro p q y hy
      by_cases h : i = j
      · by_cases h' : p = q
        · rw [s.swap hx hy, ite_eq_left (by rw [h,h'])]
        · rw [mul_smul, mul_smul, s.odd_annihilates (k := k) M hy h',
            s.odd_annihilates (k := k) M hy h', smul_zero]
      · rw [mul_smul, mul_smul, s.odd_annihilates (k := k) M hx h,
          s.odd_annihilates (k := k) M hx h, smul_zero]
    · intro a b ha hb
      rw [mul_add, add_mul, add_smul, add_smul, ha, hb]
  · intro a b ha hb
    rw [add_mul, mul_add, add_smul, add_smul, ha, hb]

include s k in
theorem commutative_quotient :
    IsMulCommutative (A ⧸ Module.annihilator A M) := by
  constructor
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Module.mem_annihilator]
  intro w
  rw [sub_smul, s.commute_on_simple (k := k) M u v w, sub_self]

include s k in
/-- A nonzero signed coefficient algebra has a nonzero commutative quotient,
without any finite generation hypothesis. -/
theorem exists_commutative_quotient [Nontrivial A] :
    ∃ (I : Ideal A) (_ : I.IsTwoSided), Nontrivial (A ⧸ I) ∧ IsMulCommutative (A ⧸ I) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let S := A ⧸ I
  have : IsSimpleModule A S := isSimpleModule_iff_isCoatom.mpr hI.1
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  let B := A ⧸ Module.annihilator A S
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr fun h =>
    not_nontrivial_iff_subsingleton.mpr (Module.annihilator_eq_top_iff.mp h) this
  exact ⟨Module.annihilator A S, inferInstance, this, s.commutative_quotient (k := k) S⟩

open scoped IsMulCommutative in
include s in
/-- A nonzero finitely generated signed coefficient algebra over an
algebraically closed field has a character, without any semisimplicity. -/
theorem exists_character [IsAlgClosed k] [Algebra.FiniteType k A] [Nontrivial A] :
    Nonempty (A →ₐ[k] k) := by
  obtain ⟨I,hI,hn,hc⟩ := s.exists_commutative_quotient (k := k)
  let B := A ⧸ I
  let f : A →ₐ[k] B := Ideal.Quotient.mkₐ k I
  have : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective f
    (Ideal.Quotient.mkₐ_surjective k I)
  obtain ⟨χ⟩ := Affine.exists_point k B
  exact ⟨χ.comp f⟩

end SignedCoefficients
end CatLib.Tannaka
