/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:30:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ClosedFibres

/-! # Specializing a chain in the generic fibre to a finite field
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000


variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ B]

theorem rational_unit {n : ℕ} (h : n ≠ 0) : IsUnit (n : B) := by
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h : (n : ℚ) ≠ 0)).map
    (algebraMap ℚ B)

theorem strict (f : A →+* B) (d : ∀ y, ∃ x n, n ≠ 0 ∧ f x = (n : ℕ) * y) :
    StrictMono (PrimeSpectrum.comap f) := by
  intro p q lt
  change p.asIdeal.comap f < q.asIdeal.comap f
  refine lt_of_le_not_ge (Ideal.comap_mono lt.le) fun h => lt.not_ge ?_
  intro y hy
  obtain ⟨x,n,t,e⟩ := d y
  have u : x ∈ q.asIdeal.comap f := show f x ∈ q.asIdeal from
    e.symm ▸ q.asIdeal.mul_mem_left _ hy
  obtain ⟨a,v⟩ := (rational_unit t : IsUnit (n : B)).exists_left_inv
  have w : f x ∈ p.asIdeal := h u
  rw [e] at w
  simpa only [← mul_assoc,v,one_mul] using p.asIdeal.mul_mem_left a w

theorem not_closed [Algebra.FiniteType ℤ A] (f : A →+* B) (p : Ideal B) [hp : p.IsPrime] :
    ¬ (p.comap f).IsMaximal := by
  intro t
  have := finite_closed (p.comap f)
  have h : Injective (algebraMap ℤ (A ⧸ p.comap f)) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    have m : Ideal.Quotient.mk (p.comap f) (n : A) = 0 := by simpa using hn
    have z : f (n : A) ∈ p := (show (n : A) ∈ p.comap f from
      Ideal.Quotient.eq_zero_iff_mem.mp m)
    rw [map_intCast] at z
    by_contra u
    have v := (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr u : (n : ℚ) ≠ 0)).map
      (algebraMap ℚ B)
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ z (by simpa using v))
  have := Finite.of_injective _ h
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ)) this

theorem closed_chain [Algebra.FiniteType ℤ A]
    (f : A →+* B) (d : ∀ y, ∃ x n, n ≠ 0 ∧ f x = (n : ℕ) * y)
    {n : ℕ} (h : n ≤ ringKrullDim B) :
    ∃ m : Ideal A, m.IsMaximal ∧ n < m.height := by
  obtain ⟨l,rfl⟩ := Order.le_krullDim_iff.mp h
  let k := LTSeries.map l (PrimeSpectrum.comap f) (strict f d)
  have t : (l.length : ℕ∞) ≤ k.last.asIdeal.height := by
    rw [PrimeSpectrum.height_eq_orderHeight]
    exact Order.length_le_height_last (p := k)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal k.last.asIdeal k.last.isPrime.ne_top
  have lt : k.last.asIdeal < m :=
    lt_of_le_of_ne le (fun e => not_closed f l.last.asIdeal (show k.last.asIdeal.IsMaximal from e.symm ▸ hm))
  refine ⟨m,hm,?_⟩
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top l.length)]
  exact (add_le_add_left t 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)


theorem clear {s : Set ℂ} {z : ℂ} (h : z ∈ Algebra.adjoin ℚ s) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : ℂ) * z ∈ Algebra.adjoin ℤ s := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => exact ⟨1,one_ne_zero,by simpa using Algebra.subset_adjoin (R := ℤ) hz⟩
  | algebraMap q =>
    have u : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    refine ⟨q.den,q.den_ne_zero,?_⟩
    change (q.den : ℂ) * (q : ℂ) ∈ _
    rw [Rat.cast_def,mul_div_cancel₀ _ u]
    exact Subalgebra.intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨n,a,b⟩ := hx
    obtain ⟨m,c,d⟩ := hy
    refine ⟨n*m,mul_ne_zero a c,?_⟩
    rw [Nat.cast_mul,show (n : ℂ) * m * (x+y) = m * (n*x) + n * (m*y) by ring]
    exact add_mem (mul_mem (Subalgebra.natCast_mem _ _) b)
      (mul_mem (Subalgebra.natCast_mem _ _) d)
  | mul x y _ _ hx hy =>
    obtain ⟨n,a,b⟩ := hx
    obtain ⟨m,c,d⟩ := hy
    refine ⟨n*m,mul_ne_zero a c,?_⟩
    rw [Nat.cast_mul,mul_mul_mul_comm]
    exact mul_mem b d

theorem closed_model {J : Type} [Finite J] {x : J → ℂ} (h : AlgebraicIndependent ℤ x)
    {s : Set ℂ} (hs : s.Finite) (hx : ∀ j, x j ∈ s) :
    ∃ m : Ideal (Algebra.adjoin ℤ s), m.IsMaximal ∧ Nat.card J < m.height := by
  let A := Algebra.adjoin ℤ s
  let B := Algebra.adjoin ℚ s
  have : Algebra.FiniteType ℚ B := .adjoin_of_finite hs
  have : Algebra.FiniteType ℤ A := .adjoin_of_finite hs
  have sub : A ≤ B.restrictScalars ℤ := Algebra.adjoin_le (fun _ u => Algebra.subset_adjoin u)
  let f : A →+* B := (Subalgebra.inclusion sub).toRingHom
  let y : J → B := fun i => ⟨x i,Algebra.subset_adjoin (hx i)⟩
  have t : AlgebraicIndependent ℤ y := AlgebraicIndependent.of_comp
    (B.val.restrictScalars ℤ) h
  apply closed_chain f _ (dimension t)
  intro z
  obtain ⟨n,u,v⟩ := clear z.property
  exact ⟨⟨_,v⟩,n,u,Subtype.ext (by change (n : ℂ) * z.val = (↑((n : B) * z) : ℂ); simp)⟩
end CatLib.Frobenius.Deformation
