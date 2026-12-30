/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:55:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Small
public import CatLib.HopfAlgebra.Quantum.RootLatticeEquiv
public import CatLib.HopfAlgebra.Quantum.LatticeTriangular
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Triangular spanning and the toral factor in the reduced small quantum group

The ordinary triangular decomposition descends to a surjective multiplication map.
Reduction modulo the toral period bounds the dimension of its middle factor even
when the root spaces have not been shown finite dimensional.
-/

@[expose] public section
noncomputable section

namespace CatLib.QuantumGroup.Lusztig
open TensorProduct Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι) (n : ℕ)

/-- The ordinary root-lattice presentation mapping to its reduced image. -/
def smallProjection : D.rootLattice.AlgebraOf →ₐ[k] reducedSmall D n :=
  let f := (reduce D n).toAlgHom.comp (fromOrdinary D)
  (f.codRestrict (reducedSmall D n) fun x => by
    rw [reducedSmall, small, ← AlgHom.range_comp]
    exact ⟨x, rfl⟩).comp (rootLatticeEquiv D).symm.toAlgHom

theorem smallProjection_surjective : Function.Surjective (smallProjection D n) := by
  rintro ⟨x,hx⟩
  rw [reducedSmall, small, ← AlgHom.range_comp] at hx
  obtain ⟨a,rfl⟩ := hx
  refine ⟨rootLatticeEquiv D a, Subtype.ext ?_⟩
  change reduce D n (fromOrdinary D ((rootLatticeEquiv D).symm (rootLatticeEquiv D a))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- The toral monomials inside the reduced small group. -/
def smallTorus (μ : ι →₀ ℤ) : reducedSmall D n :=
  smallProjection D n (D.rootLattice.toral μ)

@[simp] theorem smallTorus_zero : smallTorus D n 0 = 1 := by
  rw [smallTorus, LatticeDatum.toral_zero, map_one]

theorem smallTorus_add (μ ν : ι →₀ ℤ) :
    smallTorus D n (μ + ν) = smallTorus D n μ * smallTorus D n ν := by
  rw [smallTorus, LatticeDatum.toral_add, map_mul]
  rfl

theorem smallTorus_single (i : ι) :
    (smallTorus D n (Finsupp.single i 1) : Reduced D n) =
      reduce D n (specialize D (torus D i)) := by
  change reduce D n (fromOrdinary D ((rootLatticeEquiv D).symm
    (D.rootLattice.toral (Finsupp.single i 1)))) = _
  rw [rootLatticeEquiv_symm_toral]
  change reduce D n (fromOrdinary D (rootTorus D (D.rootLattice.root i))) = _
  rw [(compatible_rootTorus D).root, AlgHom.id_apply, K, fromOrdinary_gen]
  rfl

theorem smallTorus_period (μ : ι →₀ ℤ) : smallTorus D n (n • μ) = 1 := by
  have pow (i : ι) (r : ℕ) :
      smallTorus D n (Finsupp.single i r) = smallTorus D n (Finsupp.single i 1) ^ r := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.cast_succ, Finsupp.single_add, smallTorus_add, ih, pow_succ]
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν a b => rw [smul_add, smallTorus_add, a, b, one_mul]
  | single i m =>
    have one : smallTorus D n (n • Finsupp.single i (1 : ℤ)) = 1 := by
      rw [show n • Finsupp.single i (1 : ℤ) = Finsupp.single i (n : ℤ) by
        classical
        ext j
        by_cases h : i = j <;> simp [h], pow]
      apply Subtype.ext
      rw [Subalgebra.coe_pow, smallTorus_single]
      exact reduce_torus_pow D n i
    induction m with
    | zero => simp
    | succ m ih => rw [Finsupp.single_add, smul_add, smallTorus_add, ih, one, one_mul]
    | pred m ih =>
      rw [← sub_add_cancel (-(m : ℤ)) 1, Finsupp.single_add, smul_add, smallTorus_add, one,
        mul_one] at ih
      exact ih

/-- Ordinary root generators in one of the two halves after reduction. -/
def smallRootPart (s : Half) : Subalgebra k (reducedSmall D n) :=
  (Algebra.adjoin k (Set.range (match s with
    | .neg => D.rootLattice.lowering
    | .pos => D.rootLattice.raising))).map (smallProjection D n)

/-- The toral subalgebra, containing no additional binomial generators. -/
def smallToralPart : Subalgebra k (reducedSmall D n) :=
  (Algebra.adjoin k (Set.range D.rootLattice.toral)).map (smallProjection D n)

/-- Ordered multiplication on the three reduced subalgebras. -/
def smallTriMul :=
  Triangular.triMul (smallRootPart D n .neg).val (smallToralPart D n).val
    (smallRootPart D n .pos).val

omit [CharZero k] in
private theorem triMul_surjective_of_quotient
    {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {X Y Z : Subalgebra k A} (π : A →ₐ[k] B) (hπ : Function.Surjective π)
    (e : (X ⊗[k] Y) ⊗[k] Z ≃ₗ[k] A)
    (he : ∀ x y z, e ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = (x : A) * y * z) :
    Function.Surjective (Triangular.triMul (X.map π).val (Y.map π).val (Z.map π).val) := by
  intro y
  obtain ⟨x,rfl⟩ := hπ y
  obtain ⟨x,rfl⟩ := e.surjective x
  change π (e x) ∈ LinearMap.range (Triangular.triMul (X.map π).val (Y.map π).val (Z.map π).val)
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add, map_add]; exact add_mem a b
  | tmul x z =>
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => rw [add_tmul, map_add, map_add]; exact add_mem a b
    | tmul x y =>
      let lift (P : Subalgebra k A) (v : P) : P.map π :=
        ⟨π v, v, v.property, rfl⟩
      refine ⟨((lift X x ⊗ₜ[k] lift Y y) ⊗ₜ[k] lift Z z), ?_⟩
      rw [Triangular.triMul_tmul, he, map_mul, map_mul]
      rfl

theorem smallTriMul_surjective : Function.Surjective (smallTriMul D n) :=
  triMul_surjective_of_quotient (smallProjection D n) (smallProjection_surjective D n)
    D.rootLattice.triangularEquiv D.rootLattice.triangularEquiv_tmul

variable [Fintype ι]

/-- Toral monomials with exponents chosen in the interval `[0,n)`. -/
def smallTorusWord (a : ι → Fin n) : reducedSmall D n :=
  smallTorus D n (Finsupp.equivFunOnFinite.symm fun i => ((a i).val : ℤ))

theorem smallTorus_range (hn : 0 < n) :
    Set.range (smallTorus D n) = Set.range (smallTorusWord D n) := by
  have pos : (0 : ℤ) < n := by exact_mod_cast hn
  apply Set.Subset.antisymm
  · rintro _ ⟨μ,rfl⟩
    let a (i : ι) : Fin n := ⟨(μ i % n).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).2 (Int.emod_lt_of_pos _ pos)⟩
    let ν := Finsupp.equivFunOnFinite.symm fun i => μ i / (n : ℤ)
    let r := Finsupp.equivFunOnFinite.symm fun i => ((a i).val : ℤ)
    have h : r + n • ν = μ := by
      ext i
      simp [r, ν, a, nsmul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'),
        Int.emod_add_mul_ediv]
    refine ⟨a, ?_⟩
    change smallTorus D n r = smallTorus D n μ
    rw [← h, smallTorus_add, smallTorus_period, mul_one]
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩

theorem smallToralPart_span (hn : 0 < n) :
    (smallToralPart D n).toSubmodule = Submodule.span k (Set.range (smallTorusWord D n)) := by
  rw [← smallTorus_range D n hn, smallToralPart, ← Algebra.adjoin_image,
    ← Set.range_comp]
  change (Algebra.adjoin k (Set.range (smallTorus D n))).toSubmodule = _
  apply Algebra.adjoin_eq_span_of_subset
  apply Set.Subset.trans _ Submodule.subset_span
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨0,smallTorus_zero D n⟩
  | mul _ _ _ _ a b =>
    obtain ⟨μ,rfl⟩ := a
    obtain ⟨ν,rfl⟩ := b
    exact ⟨μ + ν,smallTorus_add D n μ ν⟩

theorem smallToralPart_finite (hn : 0 < n) : Module.Finite k (smallToralPart D n) := by
  change Module.Finite k (smallToralPart D n).toSubmodule
  rw [smallToralPart_span D n hn]
  exact Module.Finite.span_of_finite k (Set.finite_range _)

theorem finrank_smallToralPart_le (hn : 0 < n) :
    finrank k (smallToralPart D n) ≤ n ^ Fintype.card ι := by
  classical
  rw [← Subalgebra.finrank_toSubmodule, smallToralPart_span D n hn]
  exact (finrank_range_le_card _).trans (by simp)

variable [Module.Finite k (smallRootPart D n .neg)] [Module.Finite k (smallRootPart D n .pos)]

theorem reducedSmall_finite (hn : 0 < n) : Module.Finite k (reducedSmall D n) := by
  let := smallToralPart_finite D n hn
  exact Module.Finite.of_surjective _ (smallTriMul_surjective D n)

theorem finrank_reducedSmall_le (hn : 0 < n) :
    finrank k (reducedSmall D n) ≤ finrank k (smallRootPart D n .neg) *
      n ^ Fintype.card ι * finrank k (smallRootPart D n .pos) := by
  let := smallToralPart_finite D n hn
  have h := LinearMap.finrank_le_finrank_of_surjective (smallTriMul_surjective D n)
  rw [finrank_tensorProduct, finrank_tensorProduct] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (finrank_smallToralPart_le D n hn)))

end CatLib.QuantumGroup.Lusztig
