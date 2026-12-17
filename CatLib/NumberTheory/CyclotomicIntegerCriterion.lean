/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:02:27 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicIntegerNorm

/-! # Cyclotomic integers and the norm criterion for quotients of d-numbers

Dong–Palcoux–Plessis, Lemma 2.6, combines the intrinsic norm test with the
Kronecker–Weber theorem for abelian extensions of the rationals. The forward
implication and the criterion in a specified cyclotomic field are unconditional.
-/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField
open scoped IntermediateField

/-- A cyclotomic integer is an integer polynomial in a complex root of unity. -/
def IsCyclotomicInteger (x : ℂ) : Prop :=
  ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧ x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)

/-- The algebraic Kronecker–Weber statement for complex number fields. -/
def RationalKroneckerWeber : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], IsAbelianGalois ℚ K →
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧ K ≤ ℚ⟮ζ⟯

private theorem cyclotomicRing_le_field (ζ : ℂ) :
    Algebra.adjoin ℤ ({ζ} : Set ℂ) ≤ (ℚ⟮ζ⟯.toSubalgebra.restrictScalars ℤ) :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self ℚ ζ))

/-- An embedded number is a cyclotomic integer exactly when it is integral
and lies in a cyclotomic field. -/
theorem isCyclotomicInteger_iff_integral_and_field {x : ℂ} :
    IsCyclotomicInteger x ↔ IsIntegral ℤ x ∧
      ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧ ℚ⟮x⟯ ≤ ℚ⟮ζ⟯ := by
  constructor
  · rintro ⟨n,ζ,pos,prim,mem⟩
    let : NeZero n := ⟨pos.ne'⟩
    have field : x ∈ ℚ⟮ζ⟯ := cyclotomicRing_le_field ζ mem
    exact ⟨(mem_cyclotomicRing_iff_isIntegral prim field).mp mem,n,ζ,pos,prim,
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr field)⟩
  · rintro ⟨int,n,ζ,pos,prim,le⟩
    let : NeZero n := ⟨pos.ne'⟩
    exact ⟨n,ζ,pos,prim,(mem_cyclotomicRing_iff_isIntegral prim (le (mem_adjoin_simple_self ℚ x))).mpr int⟩

/-- Subfields of finite cyclotomic extensions of the rationals are abelian
Galois. This supplies the field condition even without Kronecker–Weber. -/
theorem isAbelianGalois_of_le_cyclotomic {K : IntermediateField ℚ ℂ} {n : ℕ} [NeZero n] {ζ : ℂ}
    (prim : IsPrimitiveRoot ζ n) (le : K ≤ ℚ⟮ζ⟯) : IsAbelianGalois ℚ K := by
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ := by
    change IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic ((prim.isIntegral (NeZero.pos n)).tower_top (A := ℚ)).isAlgebraic]
    exact prim.adjoin_isCyclotomicExtension ℚ
  let := IsCyclotomicExtension.isAbelianGalois {n} ℚ ℚ⟮ζ⟯
  exact IsAbelianGalois.of_algHom (inclusion le)

/-- Every cyclotomic integer generates an abelian Galois extension of the
rationals and has integral intrinsic field norm. -/
theorem IsCyclotomicInteger.norm_integer_and_abelian {x : ℂ} (h : IsCyclotomicInteger x) :
    (∃ k : ℤ, (k : ℚ) = Algebra.norm ℚ (AdjoinSimple.gen ℚ x)) ∧ IsAbelianGalois ℚ ℚ⟮x⟯ := by
  obtain ⟨int,n,ζ,pos,prim,le⟩ := isCyclotomicInteger_iff_integral_and_field.mp h
  let : NeZero n := ⟨pos.ne'⟩
  have intGen : IsIntegral ℤ (AdjoinSimple.gen ℚ x) := (isIntegral_algebraMap_iff (B := ℂ)).mp int
  let := adjoin.finiteDimensional (int.tower_top (A := ℚ))
  exact ⟨IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ intGen),
    isAbelianGalois_of_le_cyclotomic prim le⟩

/-- For a quotient of d-numbers, containment in a cyclotomic field and an
integral intrinsic norm characterize cyclotomic integrality. -/
theorem isCyclotomicInteger_div_iff_norm_and_cyclotomic_field {u v : ℂ} (hu : IsDNumber u) (hv : IsDNumber v) :
    IsCyclotomicInteger (u/v) ↔
      (∃ k : ℤ, (k : ℚ) = Algebra.norm ℚ (AdjoinSimple.gen ℚ (u/v))) ∧
        ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧ ℚ⟮u/v⟯ ≤ ℚ⟮ζ⟯ := by
  rw [isCyclotomicInteger_iff_integral_and_field,isIntegral_div_iff_quotient_norm_integer hu hv]

/-- The full norm-and-abelian-field criterion of Dong–Palcoux–Plessis
Lemma 2.6, using Kronecker–Weber only to place the generated abelian field
in a cyclotomic field. -/
theorem isCyclotomicInteger_div_iff_norm_and_abelian (kw : RationalKroneckerWeber)
    {u v : ℂ} (hu : IsDNumber u) (hv : IsDNumber v) :
    IsCyclotomicInteger (u/v) ↔
      (∃ k : ℤ, (k : ℚ) = Algebra.norm ℚ (AdjoinSimple.gen ℚ (u/v))) ∧ IsAbelianGalois ℚ ℚ⟮u/v⟯ := by
  refine ⟨IsCyclotomicInteger.norm_integer_and_abelian,fun ⟨norm,ab⟩ => ?_⟩
  have int := (isIntegral_div_iff_quotient_norm_integer hu hv).mpr norm
  let := adjoin.finiteDimensional (int.tower_top (A := ℚ))
  exact isCyclotomicInteger_iff_integral_and_field.mpr ⟨int,kw ℚ⟮u/v⟯ ab⟩

end CatLib
