/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:41:12 +08:00
-/
module

public import CatLib.RingTheory.Frobenius.Copairing

/-! # Symmetric Frobenius triples and full dualizability

The two counit identities at the unit and centrality imply the two
contraction identities on all elements. These recover both a finite
projective presentation of the underlying module and a perfect trace
pairing. Conversely, the dual sums of a perfect trace on a finite
projective algebra give its unique bicentral copairing.

See Schommer-Pries, *The classification of two-dimensional extended
topological field theories*, pp. 260–264. Statements adapted from
quantum-topology 4934c65, R0285, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
open scoped TensorProduct
namespace Frobenius
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The trace and its normalized central tensor. -/
structure IsSymmetricFrobeniusTriple (ε : A →ₗ[R] R) (e : A ⊗[R] A) : Prop where
  central : IsCentralElement e
  left : TensorProduct.lid R A (ε.rTensor A e) = 1
  right : TensorProduct.rid R A (ε.lTensor A e) = 1
  trace : ∀ x y, ε (x * y) = ε (y * x)

/-- Full dualizability in the Morita bicategory of algebras. -/
structure IsFullyDualizable (R A : Type*) [CommRing R] [Ring A] [Algebra R A] : Prop where
  separable : IsSeparableAlgebra R A
  finite : Module.Finite R A
  projective : Module.Projective R A

/-- A copairing for an associative nondegenerate bilinear form. -/
structure IsInverseCopairing (b : A →ₗ[R] A →ₗ[R] R) (e : A ⊗[R] A) : Prop where
  nondegenerate : b.Nondegenerate
  assoc : ∀ x y z, b (x * y) z = b x (y * z)
  central : IsCentralElement e
  right : ∀ a, TensorProduct.rid R A ((b.flip a).lTensor A e) = a
  left : ∀ a, TensorProduct.lid R A ((b a).rTensor A e) = a

variable {ε : A →ₗ[R] R} {e f : A ⊗[R] A} {ι : Type*} [Fintype ι]

/-- On any presentation of the tensor, the two contraction identities
hold on the whole algebra. -/
theorem IsSymmetricFrobeniusTriple.dual_sums {p q : ι → A}
    (h : IsSymmetricFrobeniusTriple ε (∑ i, p i ⊗ₜ[R] q i)) :
    (∀ a, ∑ i, ε (a * p i) • q i = a) ∧ ∀ a, ∑ i, ε (q i * a) • p i = a := by
  have l := h.left
  have r := h.right
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul,
    TensorProduct.rid_tmul] at l r
  constructor
  · intro a
    have t := congrArg (fun u => TensorProduct.lid R A (ε.rTensor A u)) (h.central a)
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at t
    simpa only [← smul_mul_assoc, one_mul,
      ← Finset.sum_mul, l] using t
  · intro a
    have t := congrArg (fun u => TensorProduct.rid R A (ε.lTensor A u)) (h.central a).symm
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at t
    simpa only [← mul_smul_comm, mul_one,
      ← Finset.mul_sum, r] using t

/-- Expanding one copairing through the other proves uniqueness. -/
theorem IsSymmetricFrobeniusTriple.unique (h : IsSymmetricFrobeniusTriple ε e)
    (k : IsSymmetricFrobeniusTriple ε f) : e = f := by
  obtain ⟨n,u,t,rfl⟩ := TensorProduct.exists_sum_tmul_eq e
  obtain ⟨m,p,q,rfl⟩ := TensorProduct.exists_sum_tmul_eq f
  exact sum_tmul_eq_of_dual_sums ε p q u t q k.dual_sums.2 fun j => h.dual_sums.1 (q j)

/-- Centrality in both variables follows from cyclicity of the trace. -/
theorem IsSymmetricFrobeniusTriple.bicentral (h : IsSymmetricFrobeniusTriple ε e)
    (w z : A) : (w ⊗ₜ[R] (1 : A)) * e * (z ⊗ₜ[R] (1 : A)) =
      ((1 : A) ⊗ₜ[R] z) * e * ((1 : A) ⊗ₜ[R] w) := by
  obtain ⟨n,p,q,rfl⟩ := TensorProduct.exists_sum_tmul_eq e
  obtain ⟨l,r⟩ := h.dual_sums
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  apply sum_tmul_eq_of_dual_sums ε p q (fun i => w * p i * z) q (fun i => z * q i * w) r
  intro j
  convert l (z * q j * w) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, h.trace _ z]
  simp only [mul_assoc]

/-- The copairing in a Frobenius triple inverts the multiplication pairing. -/
theorem IsSymmetricFrobeniusTriple.inverse (h : IsSymmetricFrobeniusTriple ε e) :
    IsInverseCopairing ((LinearMap.mul R A).compr₂ ε) e := by
  obtain ⟨n,p,q,rfl⟩ := TensorProduct.exists_sum_tmul_eq e
  obtain ⟨l,r⟩ := h.dual_sums
  refine ⟨⟨?_,?_⟩,fun x y z => congrArg ε (mul_assoc x y z),h.central,?_,?_⟩
  · intro x hx
    change ∀ y, ε (x * y) = 0 at hx
    simpa [hx] using (l x).symm
  · intro y hy
    change ∀ x, ε (x * y) = 0 at hy
    simpa [hy] using (r y).symm
  · intro a
    simpa using r a
  · intro a
    simpa using l a

/-- The identity factors through a finite projective presentation and
the trace identifies the algebra with its dual. -/
theorem IsSymmetricFrobeniusTriple.dualizable (h : IsSymmetricFrobeniusTriple ε e)
    (hs : IsSeparableAlgebra R A) :
    IsFullyDualizable R A ∧ Function.Bijective ((LinearMap.mul R A).compr₂ ε) := by
  obtain ⟨n,p,q,rfl⟩ := TensorProduct.exists_sum_tmul_eq e
  obtain ⟨l,r⟩ := h.dual_sums
  let b := (LinearMap.mul R A).compr₂ ε
  have one : (1 : Module.End R A) ∈ LinearMap.range (dualTensorHom R A A) := by
    refine ⟨∑ i, b (q i) ⊗ₜ[R] p i, ?_⟩
    ext a
    simpa [b] using r a
  refine ⟨⟨hs, Module.Finite.of_one_mem_range_dualTensorHom one,
    Module.Projective.of_one_mem_range_dualTensorHom one⟩,?_,?_⟩
  · intro a a' eq
    rw [← l a, ← l a']
    exact Finset.sum_congr rfl fun i _ => congrArg (· • q i) (LinearMap.congr_fun eq (p i))
  · intro f
    refine ⟨∑ i, f (p i) • q i, ?_⟩
    ext a
    change ε ((∑ i, f (p i) • q i) * a) = f a
    conv => rhs; rw [← r a]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Construct the unique symmetric triple for a perfect trace. The
copairing is bicentral, and no freeness hypothesis is needed. -/
theorem IsFullyDualizable.exists_copairing (h : IsFullyDualizable R A)
    (trace : ∀ x y, ε (x * y) = ε (y * x))
    (perfect : Function.Bijective ((LinearMap.mul R A).compr₂ ε)) :
    ∃ e : A ⊗[R] A, IsSymmetricFrobeniusTriple ε e ∧
      IsInverseCopairing ((LinearMap.mul R A).compr₂ ε) e ∧
      (∀ w z : A, (w ⊗ₜ[R] (1 : A)) * e * (z ⊗ₜ[R] (1 : A)) =
        ((1 : A) ⊗ₜ[R] z) * e * ((1 : A) ⊗ₜ[R] w)) ∧
      ∀ f, IsSymmetricFrobeniusTriple ε f → f = e := by
  have := h.finite
  have := h.projective
  obtain ⟨n,p,q,l,r⟩ := exists_dual_sums ε perfect
  have t : IsSymmetricFrobeniusTriple ε (∑ i, p i ⊗ₜ[R] q i) := by
    refine ⟨central_sum_of_dual_sums ε p q l r, ?_, ?_, trace⟩
    · simpa using l 1
    · simpa using r 1
  exact ⟨_,t,t.inverse,t.bicentral,fun _ k => k.unique t⟩

/-- Separable symmetric Frobenius algebras are precisely fully dualizable
algebras with a perfect trace. -/
theorem separable_symmetric_iff_fullyDualizable_trace (ε : A →ₗ[R] R) :
    ((∃ e, IsSymmetricFrobeniusTriple ε e) ∧ IsSeparableAlgebra R A) ↔
      IsFullyDualizable R A ∧ (∀ x y, ε (x * y) = ε (y * x)) ∧
        Function.Bijective ((LinearMap.mul R A).compr₂ ε) := by
  constructor
  · rintro ⟨⟨e,h⟩,hs⟩
    obtain ⟨hd,hb⟩ := h.dualizable hs
    exact ⟨hd,h.trace,hb⟩
  · rintro ⟨hd,tr,b⟩
    obtain ⟨e,h,_⟩ := hd.exists_copairing tr b
    exact ⟨⟨e,h⟩,hd.separable⟩

end Frobenius
