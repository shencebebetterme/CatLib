/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:08:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricRestriction
public import CatLib.FusionCategory.Frobenius.GeometricMonodromy
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Vandermonde
public import CatLib.NumberTheory.BoundedPowerSums

/-! # Recovering characteristic polynomials from characters

Vandermonde inversion recovers all the algebraic multiplicities from
the power traces. This allows us to semisimplify a companion, to use
only forward Frobenius polynomials as input, and to transfer finiteness
of the determinant by density.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Polynomial Set
open scoped Classical

section Powers
variable {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [CharZero K] [IsAlgClosed K] in
private theorem coefficients {s : Finset K} {a b : K → K}
    (h : ∀ n : ℕ, ∑ x ∈ s, a x * x ^ n = ∑ x ∈ s, b x * x ^ n) :
    ∀ x ∈ s, a x = b x := by
  let e := (Fintype.equivFin s).symm
  let f := fun i => (e i).val
  let v := fun i => a (f i) - b (f i)
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have z : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro i
    refine (e.sum_comp (fun x : s => (a x.val - b x.val) * x.val ^ (i : ℕ))).trans ?_
    refine (Finset.sum_attach s (fun x => (a x - b x) * x ^ (i : ℕ))).trans ?_
    simp only [sub_mul,Finset.sum_sub_distrib,h,sub_self]
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  have : f i = x := congrArg Subtype.val hi
  rw [← this]
  exact sub_eq_zero.mp (congrFun z i)

omit [CharZero K] in
private theorem powers (T : End K V) {s : Finset K}
    (sub : ∀ x, T.maxGenEigenspace x ≠ ⊥ → x ∈ s) (n : ℕ) :
    LinearMap.trace K V (T ^ n) =
      ∑ x ∈ s, (finrank K (T.maxGenEigenspace x) : K) * x ^ n := by
  rw [trace_pow_eq_sum_maxGenEigenspace]
  apply Finset.sum_subset
  · exact fun x hx => sub x (by simpa using hx)
  intro x _ h
  simp at h
  rw [h]
  simp

omit [CharZero K] [IsAlgClosed K] in
private theorem common_support (T U : End K V) :
    ∃ s : Finset K, (∀ x, T.maxGenEigenspace x ≠ ⊥ → x ∈ s) ∧
      ∀ x, U.maxGenEigenspace x ≠ ⊥ → x ∈ s := by
  have ht : {x | T.maxGenEigenspace x ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep T.independent_maxGenEigenspace
  have hu : {x | U.maxGenEigenspace x ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep U.independent_maxGenEigenspace
  let s := ht.toFinset ∪ hu.toFinset
  have t : ∀ x, T.maxGenEigenspace x ≠ ⊥ → x ∈ s :=
    fun x hx => Finset.mem_union_left _ (ht.mem_toFinset.mpr hx)
  have u : ∀ x, U.maxGenEigenspace x ≠ ⊥ → x ∈ s :=
    fun x hx => Finset.mem_union_right _ (hu.mem_toFinset.mpr hx)
  exact ⟨s,t,u⟩

/-- The power traces determine the characteristic polynomial, including
the multiplicity at zero. -/
theorem charpoly_of_powers {T U : End K V}
    (h : ∀ n : ℕ, LinearMap.trace K V (T ^ n) = LinearMap.trace K V (U ^ n)) :
    T.charpoly = U.charpoly := by
  obtain ⟨s,t,u⟩ := common_support T U
  have e : T.charpoly.roots = U.charpoly.roots := by
    apply Multiset.ext.mpr
    intro x
    rw [count_roots,count_roots,← LinearMap.finrank_maxGenEigenspace_eq,
      ← LinearMap.finrank_maxGenEigenspace_eq]
    by_cases hx : x ∈ s
    · apply Nat.cast_injective (R := K)
      exact coefficients (a := fun x => (finrank K (T.maxGenEigenspace x) : K))
        (b := fun x => (finrank K (U.maxGenEigenspace x) : K))
        (fun n => (powers T t n).symm.trans ((h n).trans (powers U u n))) x hx
    rw [not_ne_iff.mp (mt (t x) hx),not_ne_iff.mp (mt (u x) hx)]
  rw [(IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic,
    (IsAlgClosed.splits U.charpoly).eq_prod_roots_of_monic U.charpoly_monic,e]

omit [CharZero K] in
theorem powers_of_charpoly {T U : End K V} (h : T.charpoly = U.charpoly) (n : ℕ) :
    LinearMap.trace K V (T ^ n) = LinearMap.trace K V (U ^ n) := by
  obtain ⟨s,t,u⟩ := common_support T U
  rw [powers T t,powers U u]
  apply Finset.sum_congr rfl
  intro x _
  rw [LinearMap.finrank_maxGenEigenspace_eq,LinearMap.finrank_maxGenEigenspace_eq,h]

omit [CharZero K] in
theorem power_trace_roots (T : End K V) (n : ℕ) :
    LinearMap.trace K V (T ^ n) = (T.charpoly.roots.map (· ^ n)).sum := by
  have h (x : K) (hx : T.maxGenEigenspace x ≠ ⊥) : x ∈ T.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset,← Multiset.count_pos,count_roots,
      ← LinearMap.finrank_maxGenEigenspace_eq]
    have := Submodule.nontrivial_iff_ne_bot.mpr hx
    exact Module.finrank_pos
  rw [powers T h,Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul,count_roots,LinearMap.finrank_maxGenEigenspace_eq]

omit [CharZero K] [IsAlgClosed K] in
private theorem sum_on {s : Finset K} (u : Multiset K) (sub : u.toFinset ⊆ s) (n : ℕ) :
    (u.map (· ^ (n+1))).sum =
      ∑ x ∈ s, ((u.count x : K) * x) * x ^ n := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul,pow_succ',mul_assoc]
  apply Finset.sum_subset sub
  intro x _ h
  rw [Multiset.mem_toFinset] at h
  rw [Multiset.count_eq_zero_of_notMem h,Nat.cast_zero,zero_mul]

omit [IsAlgClosed K] in
/-- Multisets without zero are determined by their strictly positive
power sums. In particular their cardinalities need not be known. -/
theorem multiset_of_powers {u v : Multiset K} (hu : 0 ∉ u) (hv : 0 ∉ v)
    (h : ∀ n : ℕ, 0 < n → (u.map (· ^ n)).sum = (v.map (· ^ n)).sum) : u = v := by
  let s := u.toFinset ∪ v.toFinset
  have l : u.toFinset ⊆ s := Finset.subset_union_left
  have r : v.toFinset ⊆ s := Finset.subset_union_right
  have e := coefficients (s := s) (a := fun x => (u.count x : K) * x)
    (b := fun x => (v.count x : K) * x)
    (fun n => (sum_on u l n).symm.trans ((h _ (Nat.succ_pos n)).trans (sum_on v r n)))
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x ∈ s
  · have nz : x ≠ 0 := by
      rintro rfl
      simp [s,hu,hv] at hx
    exact Nat.cast_injective (R := K) (mul_right_cancel₀ nz (e x hx))
  rw [Multiset.count_eq_zero_of_notMem (fun a => hx (l (Multiset.mem_toFinset.mpr a))),
    Multiset.count_eq_zero_of_notMem (fun a => hx (r (Multiset.mem_toFinset.mpr a)))]

end Powers

variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ τ : Representation ℂ A V}

theorem charpoly_of_character (h : character ρ = character τ) (x : A) :
    (ρ x).charpoly = (τ x).charpoly := by
  apply charpoly_of_powers
  intro n
  rw [← map_pow,← map_pow]
  exact congrFun h _

theorem character_of_charpoly {x : A} (h : (ρ x).charpoly = (τ x).charpoly) :
    character ρ x = character τ x := by
  unfold character
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits (ρ x).charpoly),
    End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits (τ x).charpoly),h]

private theorem inverse_polynomial (ρ : Representation ℂ A V) (x : A) :
    (ρ x⁻¹).charpoly = (-1) ^ finrank ℂ V *
      C (Ring.inverse (LinearMap.det (ρ x))) * (ρ x).charpoly.reverse := by
  let B := Module.finBasis ℂ V
  let M := (LinearMap.toMatrixAlgEquiv B).toMonoidHom.comp ρ
  have inv : (M x)⁻¹ = M x⁻¹ := Matrix.inv_eq_right_inv (by
    rw [← map_mul,mul_inv_cancel,map_one])
  have pol := Matrix.charpoly_inv (M x) ((Group.isUnit x).map M)
  rw [inv,← Matrix.reverse_charpoly,Fintype.card_fin] at pol
  change (LinearMap.toMatrix B B (ρ x⁻¹)).charpoly = (-1) ^ finrank ℂ V *
    C (Ring.inverse (LinearMap.toMatrix B B (ρ x)).det) *
    (LinearMap.toMatrix B B (ρ x)).charpoly.reverse at pol
  rwa [LinearMap.charpoly_toMatrix,LinearMap.det_toMatrix,LinearMap.charpoly_toMatrix] at pol

theorem inverse_of_charpoly {x : A} (h : (ρ x).charpoly = (τ x).charpoly) :
    (ρ x⁻¹).charpoly = (τ x⁻¹).charpoly := by
  rw [inverse_polynomial,inverse_polynomial,LinearMap.det_eq_sign_charpoly_coeff,
    LinearMap.det_eq_sign_charpoly_coeff,h]

theorem finite_det_of_charpoly [TopologicalSpace A] {L : Type} [NormedField L]
    {ι : ℂ →+* L} {D : Set A} (d : Dense D) (c : PlaceContinuous ι τ)
    (f : determinantFinite ρ) (h : ∀ x ∈ D, (ρ x).charpoly = (τ x).charpoly) :
    determinantFinite τ := by
  apply f.subset
  rintro _ ⟨x,rfl⟩
  have sub : D ⊆ (fun x => ι (LinearMap.det (τ x))) ⁻¹'
      (ι '' range fun a => LinearMap.det (ρ a)) := by
    intro a ha
    refine ⟨_,⟨a,rfl⟩,?_⟩
    dsimp only
    rw [LinearMap.det_eq_sign_charpoly_coeff,LinearMap.det_eq_sign_charpoly_coeff,h a ha]
  obtain ⟨_,⟨a,rfl⟩,e⟩ := closure_minimal sub ((f.image ι).isClosed.preimage c.det) (d x)
  exact ⟨a,ι.injective e⟩

end CatLib.Frobenius.External.Companion
