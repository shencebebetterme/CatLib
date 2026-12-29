/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:45:24 +08:00
-/
module

public import CatLib.LinearAlgebra.DyadicMoments
public import CatLib.LinearAlgebra.DyadicRows
public import CatLib.NumberTheory.ResidueFrobenius
public import Mathlib.Data.Int.ModEq

/-! # Dyadic pairing of ordinary and signed characters in rank five

At a prime over two the two multiplication tables coincide. Frobenius
separates all five rows of each character matrix, identifying a unique
pairing. Divisibility of the differences of dyadic moments then forces
the paired codegrees to agree in the original complex field.

This supplies the two-primary character comparison in §4.2 of
*Grothendieck rings of complex fusion categories: rank 5*
(Hexagon 2611.00986v3).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open Matrix NumberField

/-- An integral character matrix. Entries may vanish, including after
reduction at a prime above two. -/
structure IntegralCharacterTable (K : IntermediateField ℚ ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ)
    (M : Fin 5 → Fin 5 → Fin 5 → ℤ) : Prop where
  mem (i j) : A i j ∈ K
  integral (i j) : IsIntegral ℤ (A i j)
  one (i) : A i 0 = 1
  orth (i k) (h : i ≠ k) : ∑ j, A i j*A k j = 0
  mul (i j k) : A i j*A i k = ∑ l, (M j k l : ℂ)*A i l
/-- A rank-five character table of algebraic units with orthogonal rows
and a Galois action of exponent dividing five. -/
structure DyadicCharacterTable (K : IntermediateField ℚ ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ)
    (M : Fin 5 → Fin 5 → Fin 5 → ℤ) : Prop extends IntegralCharacterTable K A M where
  invIntegral (i j) : IsIntegral ℤ (A i j)⁻¹
  nonzero (i j) : A i j ≠ 0
  galois (σ : ℂ ≃ₐ[ℚ] ℂ) : ∃ π : Equiv.Perm (Fin 5), π^5 = 1 ∧ ∀ i j, σ (A i j) = A (π i) j

namespace IntegralCharacterTable
variable {K : IntermediateField ℚ ℂ} {A : Matrix (Fin 5) (Fin 5) ℂ}
    {M : Fin 5 → Fin 5 → Fin 5 → ℤ}

/-- The matrix in the ring of integers of the field of values. -/
def integerTable (a : IntegralCharacterTable K A M) : Matrix (Fin 5) (Fin 5) (𝓞 K) :=
  Matrix.of fun i j => ⟨⟨A i j,a.mem i j⟩,
    (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom K.val.injective).mp (a.integral i j)⟩

/-- Separation at a dyadic prime with a chosen Frobenius lift. It
suffices to prove this for only one of the two character tables. -/
def Separated (a : IntegralCharacterTable K A M) : Prop :=
  ∀ {F : Type} [Field F] [CharP F 2] (q : 𝓞 K →+* F) (σ : ℂ ≃ₐ[ℚ] ℂ),
    (∀ x y : 𝓞 K, σ ((x : K) : ℂ) = ((y : K) : ℂ) → q y = q x ^ 2) →
    Function.Injective (q.mapMatrix a.integerTable)

/-- Character relations commute with reduction. -/
theorem reduce (a : IntegralCharacterTable K A M) {F : Type*} [Field F] (q : 𝓞 K →+* F) :
    (∀ i, q.mapMatrix a.integerTable i 0 = 1) ∧
    (∀ i, IsMultiplicativeRow (fun j k l => (M j k l : F)) (q.mapMatrix a.integerTable i)) ∧
    (∀ i k, i ≠ k → ∑ j, q.mapMatrix a.integerTable i j * q.mapMatrix a.integerTable k j = 0) := by
  let φ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have hφ : Function.Injective φ := K.val.injective.comp RingOfIntegers.coe_injective
  let T := a.integerTable
  have val (i j) : φ (T i j) = A i j := rfl
  have h1 (i) : T i 0 = 1 := hφ (by rw [val,a.one,map_one])
  have h2 (i k) (ne : i ≠ k) : ∑ j, T i j*T k j = 0 := by
    apply hφ
    simp only [map_sum,map_mul,val,map_zero,a.orth i k ne]
  have h3 (i j k) : T i j * T i k = ∑ l, (M j k l : 𝓞 K)*T i l := by
    apply hφ
    simp only [map_sum,map_mul,val,map_intCast,a.mul i j k]
  let U := q.mapMatrix T
  have one (i) : U i 0 = 1 := by change q (T i 0) = 1;rw [h1,map_one]
  have mul (i) : IsMultiplicativeRow (fun j k l => (M j k l : F)) (U i) := by
    intro j k
    simpa only [map_sum,map_mul,map_intCast] using! congrArg q (h3 i j k)
  have orth (i k) (ne : i ≠ k) : ∑ j, U i j*U k j = 0 := by
    simpa only [map_sum,map_mul,map_zero] using! congrArg q (h2 i k ne)
  exact ⟨one,mul,orth⟩

theorem nonzero_of_reduction (a : IntegralCharacterTable K A M) {F : Type*} [Field F]
    (q : 𝓞 K →+* F) (inj : Function.Injective (q.mapMatrix a.integerTable))
    (i : Fin 5) : ∑ j, A i j ^ 2 ≠ 0 := by
  obtain ⟨one,mul,orth⟩ := a.reduce q
  let U := q.mapMatrix a.integerTable
  let φ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have hφ : Function.Injective φ := K.val.injective.comp RingOfIntegers.coe_injective
  let T := a.integerTable
  have val (i j) : φ (T i j) = A i j := rfl
  have norm := sum_sq_row_ne_zero U (IsMultiplicativeRow.det_ne_zero mul one inj) orth i
  intro zero
  have z : ∑ j, T i j ^ 2 = 0 := by
    apply hφ
    simp only [map_sum,map_pow,val,map_zero,zero]
  apply norm
  simpa only [map_sum,map_pow,map_zero] using! congrArg q z

end IntegralCharacterTable

namespace DyadicCharacterTable
variable {K : IntermediateField ℚ ℂ} {A : Matrix (Fin 5) (Fin 5) ℂ}
    {M : Fin 5 → Fin 5 → Fin 5 → ℤ}

private theorem unit (a : DyadicCharacterTable K A M) (i j) :
    IsUnit (a.toIntegralCharacterTable.integerTable i j) := by
  let w : 𝓞 K := ⟨⟨(A i j)⁻¹,K.inv_mem (a.mem i j)⟩,
    (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom K.val.injective).mp (a.invIntegral i j)⟩
  apply IsUnit.of_mul_eq_one w
  exact RingOfIntegers.coe_injective (K.val.injective (mul_inv_cancel₀ (a.nonzero i j)))

/-- Reduction at a prime over two preserves multiplicativity and
separates the five characters. In particular no codegree vanishes. -/
theorem reduction (a : DyadicCharacterTable K A M) {F : Type*} [Field F] [CharP F 2]
    (q : 𝓞 K →+* F) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (frob : ∀ x y : 𝓞 K, σ ((x : K) : ℂ) = ((y : K) : ℂ) → q y = q x ^ 2) :
    (∀ i, q.mapMatrix a.toIntegralCharacterTable.integerTable i 0 = 1) ∧
    (∀ i, IsMultiplicativeRow (fun j k l => (M j k l : F)) (q.mapMatrix a.toIntegralCharacterTable.integerTable i)) ∧
    Function.Injective (q.mapMatrix a.toIntegralCharacterTable.integerTable) ∧ (∀ i, ∑ j, A i j ^ 2 ≠ 0) := by
  obtain ⟨one,mul,orth⟩ := a.reduce q
  let T := a.toIntegralCharacterTable.integerTable
  let U := q.mapMatrix T
  obtain ⟨π,period,action⟩ := a.galois σ
  have inj : Function.Injective U :=
    dyadic_rows_injective (by decide) (by decide) U (fun i j => ((a.unit i j).map q).ne_zero)
      orth π period (fun i j => (frob (T i j) (T (π i) j) (action i j)).symm)
  exact ⟨one,mul,inj,a.nonzero_of_reduction q inj⟩

theorem separated (a : DyadicCharacterTable K A M) :
    a.toIntegralCharacterTable.Separated := by
  intro F _ _ q σ frob
  exact (a.reduction q σ frob).2.2.1

end DyadicCharacterTable

/-- Ordinary and signed multiplication tables agree modulo two. When
their dyadic moment differences satisfy the central sign divisibility,
the entire list of formal codegrees agrees up to a permutation. -/
theorem dyadic_codegrees_match_of_separated (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {M N : Fin 5 → Fin 5 → Fin 5 → ℤ}
    (a : IntegralCharacterTable K A M) (b : IntegralCharacterTable K B N)
    (sep : b.Separated)
    (cong : ∀ i j k, M i j k ≡ N i j k [ZMOD 2])
    (D E : Fin 5 → ℂ) (d : ∀ i, D i = ∑ j, A i j ^ 2) (e : ∀ i, E i = ∑ j, B i j ^ 2)
    (t : Fin 5 → ℕ → ℕ) (div : ∃ v : ℕ, ∀ j n, 2^(n-v) ∣ t j n)
    (mom : (∀ i, D i ≠ 0) → (∀ i, E i ≠ 0) → ∀ j n, (∑ i, (A i j^(2^n)/D i - B i j^(2^n)/E i)) = (t j n : ℂ)) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, D (π i) = E i := by
  obtain ⟨P,hP,two,σ,frob⟩ := exists_residue_frobenius K Nat.prime_two
  rw [Nat.cast_ofNat] at two
  let F := 𝓞 K ⧸ P
  let q := Ideal.Quotient.mk P
  let : Field F := Ideal.Quotient.field P
  have zero : (2 : F) = 0 := by
    rw [← map_ofNat q 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr two
  let : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat] using zero)
  have cast (i j k) : (N i j k : F) = (M i j k : F) := by
    obtain ⟨c,hc⟩ := (cong i j k).dvd
    rw [← sub_eq_zero,← Int.cast_sub,hc,Int.cast_mul,Int.cast_ofNat,zero,zero_mul]
  obtain ⟨a1,am,ao⟩ := a.reduce q
  obtain ⟨b1,bm,bo⟩ := b.reduce q
  simp only [cast] at bm
  have bi := sep q σ frob
  have bdet := IsMultiplicativeRow.det_ne_zero bm b1 bi
  -- An ordinary row must coincide with a signed row. A repetition
  -- would make the corresponding signed self-pairing zero.
  have ai : Function.Injective (q.mapMatrix a.integerTable) := by
    intro i j eq
    by_contra ne
    obtain ⟨k,hk⟩ := (am i).exists_row (a1 i) bm bdet
    have h := ao i j ne
    rw [← eq,hk] at h
    exact sum_sq_row_ne_zero _ bdet bo k (by simpa only [sq] using h)
  have ad := a.nonzero_of_reduction q ai
  have be := b.nonzero_of_reduction q bi
  have mom := mom (fun i => by rw [d];exact ad _) (fun i => by rw [e];exact be _)
  have adet := IsMultiplicativeRow.det_ne_zero am a1 ai
  obtain ⟨π,pair⟩ := IsMultiplicativeRow.matching am adet bm b1 bi
  let T := a.integerTable.submatrix π id
  have same (i j) : T i j - b.integerTable i j ∈ P :=
    Ideal.Quotient.eq.mp (congrFun (pair i) j)
  have unit : T.det ∉ P := by
    have eq : q.mapMatrix T = q.mapMatrix b.integerTable := Matrix.ext fun i => congrFun (pair i)
    intro bad
    apply bdet
    rw [← eq,← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr bad
  have match_deg : (fun i => D (π i)) = E := by
    refine dyadic_codegrees_eq K P two T b.integerTable same unit (fun i => D (π i)) E
      (fun i => d (π i)) e (fun i => by rw [d];exact ad _) (fun i => by rw [e];exact be _)
      t div (fun j n => ?_)
    change (∑ i, (A (π i) j^(2^n)/D (π i) - B i j^(2^n)/E i)) = (t j n : ℂ)
    rw [Finset.sum_sub_distrib,Equiv.sum_comp π (fun i => A i j^(2^n)/D i),
      ← Finset.sum_sub_distrib,mom]
  exact ⟨π,congrFun match_deg⟩

/-- In the case of two tables of units, separation follows from the
prime-period Frobenius action. -/
theorem dyadic_character_codegrees_match (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {M N : Fin 5 → Fin 5 → Fin 5 → ℤ}
    (a : DyadicCharacterTable K A M) (b : DyadicCharacterTable K B N)
    (cong : ∀ i j k, M i j k ≡ N i j k [ZMOD 2])
    (D E : Fin 5 → ℂ) (d : ∀ i, D i = ∑ j, A i j ^ 2) (e : ∀ i, E i = ∑ j, B i j ^ 2)
    (t : Fin 5 → ℕ → ℕ) (div : ∃ v : ℕ, ∀ j n, 2^(n-v) ∣ t j n)
    (mom : ∀ j n, (∑ i, (A i j^(2^n)/D i - B i j^(2^n)/E i)) = (t j n : ℂ)) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, D (π i) = E i := by
  exact dyadic_codegrees_match_of_separated K a.toIntegralCharacterTable
    b.toIntegralCharacterTable b.separated cong D E d e t div (fun _ _ => mom)

end CatLib.RankFive
