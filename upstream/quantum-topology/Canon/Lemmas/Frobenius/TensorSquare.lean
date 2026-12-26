/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Elements of the tensor square of an algebra: centrality, products, transport, averaging, examples.
-/
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
/-! # Elements of the tensor square of an algebra -/

open scoped TensorProduct

namespace Frobenius

/-! ## Elementary matrices in `Matrix n n k ⊗[k] Matrix n n k` -/

namespace MatrixWitness

variable (k : Type*) [CommRing k] (n : Type*) [Fintype n] [DecidableEq n]

/-- The element `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` of `Matrix n n k ⊗[k] Matrix n n k`. -/
noncomputable def sepElement (a : n) : Matrix n n k ⊗[k] Matrix n n k :=
  ∑ i : n, Matrix.single i a (1 : k) ⊗ₜ[k] Matrix.single a i (1 : k)

variable {k n}

omit [Fintype n] in
/-- A scalar can be moved across the tensor sign between two elementary matrices. -/
theorem single_tmul_single_comm (a b c d : n) (x : k) :
    Matrix.single a b x ⊗ₜ[k] Matrix.single c d (1 : k) =
      Matrix.single a b (1 : k) ⊗ₜ[k] Matrix.single c d x := by
  have h1 : Matrix.single a b x = x • Matrix.single a b (1 : k) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h2 : Matrix.single c d x = x • Matrix.single c d (1 : k) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h1, h2, TensorProduct.smul_tmul]

/-- The identity matrix is the sum of the diagonal elementary matrices. -/
theorem sum_single_diag : ∑ i : n, Matrix.single i i (1 : k) = (1 : Matrix n n k) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.single_apply]
    split_ifs with h'
    · exact absurd (h'.1.symm.trans h'.2) h
    · rfl

/-- The element `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` is central: `(w ⊗ 1) * e = e * (1 ⊗ w)`. -/
theorem sepElement_central (a : n) (w : Matrix n n k) :
    (w ⊗ₜ[k] (1 : Matrix n n k)) * sepElement k n a =
      sepElement k n a * ((1 : Matrix n n k) ⊗ₜ[k] w) := by
  classical
  induction w using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    rw [TensorProduct.add_tmul, add_mul, hp, hq, TensorProduct.tmul_add, mul_add]
  | h_std_basis c d x =>
    unfold sepElement
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single d, Finset.sum_eq_single c]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, one_mul, mul_one,
        one_mul]
      exact single_tmul_single_comm c a a d x
    · intro i _ hi
      rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := hi),
        TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ c) h
    · intro i _ hi
      rw [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne (h := Ne.symm hi),
        TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ d) h

/-- The multiplication map sends `∑ᵢ Eᵢₐ ⊗ Eₐᵢ` to the identity matrix. -/
theorem mul'_sepElement (a : n) :
    LinearMap.mul' k (Matrix n n k) (sepElement k n a) = 1 := by
  unfold sepElement
  simp only [map_sum, LinearMap.mul'_apply, Matrix.single_mul_single_same, mul_one]
  exact sum_single_diag

end MatrixWitness

/-! ## The tensor `1 ⊗ 1` of `(k × k) ⊗[k] (k × k)` -/

namespace ProdWitness

variable (k : Type*) [CommRing k]

end ProdWitness

/-! ## The tensor square of a finite product of algebras -/

section Pi

variable {k ι : Type*} [CommRing k] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]

/-- Left multiplication by `w ⊗ 1` on the image of the `i`-th factor only sees `w i`. -/
theorem tmul_one_mul_map_single (i : ι) (w : Π i, A i) (t : A i ⊗[k] A i) :
    (w ⊗ₜ[k] (1 : Π i, A i)) *
        TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) t =
      TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i)
        ((w i ⊗ₜ[k] (1 : A i)) * t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.coe_single, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, ← Pi.single_mul_right]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- Right multiplication by `1 ⊗ w` on the image of the `i`-th factor only sees `w i`. -/
theorem map_single_mul_one_tmul (i : ι) (w : Π i, A i) (t : A i ⊗[k] A i) :
    TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) t *
        ((1 : Π i, A i) ⊗ₜ[k] w) =
      TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i)
        (t * ((1 : A i) ⊗ₜ[k] w i)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.coe_single, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, ← Pi.single_mul_left]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- The multiplication map on the image of the `i`-th factor. -/
theorem mul'_map_single (i : ι) (t : A i ⊗[k] A i) :
    LinearMap.mul' k (Π i, A i)
        (TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) t) =
      Pi.single i (LinearMap.mul' k (A i) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [Pi.single_mul]
  | add x y hx hy => simp only [map_add, hx, hy, Pi.single_add]

variable [Fintype ι]

/-- The element of `(Π i, A i) ⊗ (Π i, A i)` assembled from elements `e i` of `A i ⊗ A i`:
the sum of their images under the inclusions of the factors. -/
noncomputable def piTensor (e : ∀ i, A i ⊗[k] A i) : (Π i, A i) ⊗[k] (Π i, A i) :=
  ∑ i, TensorProduct.map (LinearMap.single k A i) (LinearMap.single k A i) (e i)

/-- If every `e i` satisfies `(w ⊗ 1) * e i = e i * (1 ⊗ w)` in `A i ⊗ A i`, then `piTensor e`
satisfies the same identity in the tensor square of the product algebra. -/
theorem piTensor_central {e : ∀ i, A i ⊗[k] A i}
    (he : ∀ i (w : A i), (w ⊗ₜ[k] (1 : A i)) * e i = e i * ((1 : A i) ⊗ₜ[k] w))
    (w : Π i, A i) :
    (w ⊗ₜ[k] (1 : Π i, A i)) * piTensor e = piTensor e * ((1 : Π i, A i) ⊗ₜ[k] w) := by
  simp only [piTensor, Finset.mul_sum, Finset.sum_mul, tmul_one_mul_map_single,
    map_single_mul_one_tmul, he]

/-- If every `e i` multiplies to `1`, then so does `piTensor e`. -/
theorem mul'_piTensor {e : ∀ i, A i ⊗[k] A i} (he : ∀ i, LinearMap.mul' k (A i) (e i) = 1) :
    LinearMap.mul' k (Π i, A i) (piTensor e) = 1 := by
  simp only [piTensor, map_sum, mul'_map_single, he]
  exact Finset.univ_sum_single (1 : Π i, A i)

end Pi

/-! ## Tensor squares under a change of algebra and of base ring -/

section Tower

variable {k A B : Type*} (K : Type*) [CommRing k] [CommRing K] [Algebra k K] [Ring A]
  [Algebra k A] [Ring B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]

/-- The algebra map `A ⊗[k] A → B ⊗[K] B` sending `x ⊗ y` to `φ x ⊗ φ y`, for an algebra map
`φ : A → B` into an algebra over a commutative `k`-algebra `K`. -/
noncomputable def tensorTower (φ : A →ₐ[k] B) : A ⊗[k] A →ₐ[k] B ⊗[K] B :=
  (Algebra.TensorProduct.mapOfCompatibleSMul K k k B B).comp (Algebra.TensorProduct.map φ φ)

/-- The value of `tensorTower K φ` on a pure tensor. -/
@[simp]
theorem tensorTower_tmul (φ : A →ₐ[k] B) (x y : A) :
    tensorTower K φ (x ⊗ₜ[k] y) = φ x ⊗ₜ[K] φ y := rfl

/-- If `B` is spanned over `K` by the image of `φ : A → B`, then `tensorTower K φ` sends an
element `e` with `(w ⊗ 1) * e = e * (1 ⊗ w)` for all `w : A` to an element with the same
property for all `w : B`. -/
theorem tensorTower_central (φ : A →ₐ[k] B) (hφ : Submodule.span K (Set.range φ) = ⊤)
    {e : A ⊗[k] A} (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) (w : B) :
    (w ⊗ₜ[K] (1 : B)) * tensorTower K φ e = tensorTower K φ e * ((1 : B) ⊗ₜ[K] w) := by
  have hw : w ∈ Submodule.span K (Set.range φ) := hφ ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have := congrArg (tensorTower K φ) (he a)
    simpa using this
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, mul_add, hx, hy]
  | smul c x _ hx =>
    rw [← TensorProduct.smul_tmul', smul_mul_assoc, hx, TensorProduct.tmul_smul, mul_smul_comm]

/-- The multiplication map of `B` on the image of `tensorTower K φ` is `φ` applied to the
multiplication map of `A`. -/
theorem mul'_tensorTower (φ : A →ₐ[k] B) (e : A ⊗[k] A) :
    LinearMap.mul' K B (tensorTower K φ e) = φ (LinearMap.mul' k A e) := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Tower

section BaseChange

variable {k A : Type*} (K : Type*) [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]

end BaseChange

/-! ## Descent from `K ⊗ A` to `A` -/

section Descent

variable {k K A : Type*} [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]

/-- Every element of `(K ⊗ A) ⊗[K] (K ⊗ A)` is a sum of elements `(c ⊗ x) ⊗ (d ⊗ y)`. -/
theorem baseChange_tensor_induction {motive : (K ⊗[k] A) ⊗[K] (K ⊗[k] A) → Prop}
    (tmul : ∀ (c d : K) (x y : A), motive ((c ⊗ₜ[k] x) ⊗ₜ[K] (d ⊗ₜ[k] y)))
    (add : ∀ s t, motive s → motive t → motive (s + t)) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    motive t := by
  induction t using TensorProduct.inductionOn with
  | tmul b b' =>
    induction b using TensorProduct.inductionOn with
    | tmul c x =>
      induction b' using TensorProduct.inductionOn with
      | tmul d y => exact tmul c d x y
      | add p q hp hq => rw [TensorProduct.tmul_add]; exact add _ _ hp hq
    | add p q hp hq => rw [TensorProduct.add_tmul]; exact add _ _ hp hq
  | add s t hs ht => exact add _ _ hs ht

/-- The `k`-linear map `(K ⊗ A) ⊗[K] (K ⊗ A) → A ⊗ A` obtained from a `k`-linear functional
`ρ` on `K`: it sends `(c ⊗ x) ⊗ (d ⊗ y)` to `ρ (c * d) • (x ⊗ y)`. -/
noncomputable def descend (ρ : K →ₗ[k] k) : (K ⊗[k] A) ⊗[K] (K ⊗[k] A) →ₗ[k] A ⊗[k] A :=
  (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ ρ.rTensor (A ⊗[k] A) ∘ₗ
    ((TensorProduct.AlgebraTensorModule.distribBaseChange k K A A).symm.restrictScalars
      k).toLinearMap

/-- The value of `descend ρ` on `(c ⊗ x) ⊗ (d ⊗ y)`. -/
theorem descend_tmul (ρ : K →ₗ[k] k) (c d : K) (x y : A) :
    descend ρ ((c ⊗ₜ[k] x) ⊗ₜ[K] (d ⊗ₜ[k] y)) = ρ (c * d) • (x ⊗ₜ[k] y) := by
  simp [descend]

/-- `descend ρ` turns left multiplication by `(1 ⊗ a) ⊗ 1` into left multiplication by
`a ⊗ 1`. -/
theorem descend_tmul_one_mul (ρ : K →ₗ[k] k) (a : A) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    descend ρ ((((1 : K) ⊗ₜ[k] a) ⊗ₜ[K] (1 : K ⊗[k] A)) * t) =
      (a ⊗ₜ[k] (1 : A)) * descend ρ t := by
  induction t using baseChange_tensor_induction with
  | tmul c d x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, descend_tmul, mul_smul_comm]
  | add s t hs ht => simp only [mul_add, map_add, hs, ht]

/-- `descend ρ` turns right multiplication by `1 ⊗ (1 ⊗ a)` into right multiplication by
`1 ⊗ a`. -/
theorem descend_mul_one_tmul (ρ : K →ₗ[k] k) (a : A) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    descend ρ (t * ((1 : K ⊗[k] A) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] a))) =
      descend ρ t * ((1 : A) ⊗ₜ[k] a) := by
  induction t using baseChange_tensor_induction with
  | tmul c d x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, descend_tmul, smul_mul_assoc]
  | add s t hs ht => simp only [add_mul, map_add, hs, ht]

/-- The multiplication map of `A` on `descend ρ t` is `ρ ⊗ id` applied to the product of `t`
in `K ⊗ A`. -/
theorem mul'_descend (ρ : K →ₗ[k] k) (t : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :
    LinearMap.mul' k A (descend ρ t) =
      TensorProduct.lid k A (ρ.rTensor A (LinearMap.mul' K (K ⊗[k] A) t)) := by
  induction t using baseChange_tensor_induction with
  | tmul c d x y => simp [descend_tmul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- If `u` in the tensor square of `K ⊗ A` over `K` satisfies `(w ⊗ 1) * u = u * (1 ⊗ w)` for
all `w`, then `descend ρ u` satisfies the same identity in `A ⊗ A`. -/
theorem descend_central (ρ : K →ₗ[k] k) {u : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)}
    (hu : ∀ w : K ⊗[k] A, (w ⊗ₜ[K] (1 : K ⊗[k] A)) * u = u * ((1 : K ⊗[k] A) ⊗ₜ[K] w))
    (a : A) :
    (a ⊗ₜ[k] (1 : A)) * descend ρ u = descend ρ u * ((1 : A) ⊗ₜ[k] a) := by
  rw [← descend_tmul_one_mul, hu, descend_mul_one_tmul]

/-- If `u` multiplies to `1` in `K ⊗ A` and `ρ 1 = 1`, then `descend ρ u` multiplies to `1`
in `A`. -/
theorem mul'_descend_eq_one (ρ : K →ₗ[k] k) (hρ : ρ 1 = 1)
    {u : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)} (hu : LinearMap.mul' K (K ⊗[k] A) u = 1) :
    LinearMap.mul' k A (descend ρ u) = 1 := by
  rw [mul'_descend, hu, Algebra.TensorProduct.one_def]
  simp [hρ]

end Descent

/-! ## Averaging against a central tensor -/

section Averaging

variable {k A M : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M]

/-- For a `k`-linear endomorphism `p` of an `A`-module `M`, the `k`-linear map sending a tensor
`u = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` to the endomorphism `m ↦ ∑ xᵢ • p (yᵢ • m)`. -/
noncomputable def averaged (p : Module.End k M) : A ⊗[k] A →ₗ[k] Module.End k M :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun x y => Algebra.lsmul k k M x ∘ₗ p ∘ₗ Algebra.lsmul k k M y)
      (fun x x' y => by ext m; simp)
      (fun c x y => by ext m; simp)
      (fun x y y' => by ext m; simp)
      (fun c x y => by ext m; simp [smul_comm x c]))

/-- On a pure tensor, `averaged p (x ⊗ y)` is `m ↦ x • p (y • m)`. -/
@[simp]
theorem averaged_tmul (p : Module.End k M) (x y : A) (m : M) :
    averaged p (x ⊗ₜ[k] y) m = x • p (y • m) := by
  simp [averaged]

/-- `averaged p (u * (1 ⊗ a))` at `m` is `averaged p u` at `a • m`. -/
theorem averaged_mul_one_tmul (p : Module.End k M) (u : A ⊗[k] A) (a : A) (m : M) :
    averaged p (u * ((1 : A) ⊗ₜ[k] a)) m = averaged p u (a • m) := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => simp [mul_smul]
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]

/-- `averaged p ((a ⊗ 1) * u)` at `m` is `a • averaged p u m`. -/
theorem averaged_tmul_one_mul (p : Module.End k M) (u : A ⊗[k] A) (a : A) (m : M) :
    averaged p ((a ⊗ₜ[k] (1 : A)) * u) m = a • averaged p u m := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => simp [mul_smul]
  | add u₁ u₂ h₁ h₂ => simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂, smul_add]

/-- If `p` takes its values in an `A`-submodule `N`, so does `averaged p u`. -/
theorem averaged_mem (p : Module.End k M) (N : Submodule A M) (hp : ∀ m, p m ∈ N)
    (u : A ⊗[k] A) (m : M) : averaged p u m ∈ N := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => simpa using N.smul_mem x (hp _)
  | add u₁ u₂ h₁ h₂ => simpa using N.add_mem h₁ h₂

/-- If `p` fixes the elements of an `A`-submodule `N`, then `averaged p u` acts on `N` as the
product `∑ xᵢ yᵢ` of `u = ∑ xᵢ ⊗ yᵢ`. -/
theorem averaged_apply_of_mem (p : Module.End k M) (N : Submodule A M) (hp : ∀ n ∈ N, p n = n)
    (u : A ⊗[k] A) {n : M} (hn : n ∈ N) : averaged p u n = LinearMap.mul' k A u • n := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => simp [hp _ (N.smul_mem y hn), mul_smul]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_smul]

/-- Averaging a `k`-linear retraction: let `u = ∑ xᵢ ⊗ yᵢ` satisfy `(w ⊗ 1) * u = u * (1 ⊗ w)`
for all `w` and `∑ xᵢ yᵢ = 1`.  If an `A`-submodule `N` of `M` is the image of a `k`-linear
projection `p`, then `m ↦ ∑ xᵢ • p (yᵢ • m)` is an `A`-linear retraction of `M` onto `N`. -/
theorem exists_linear_retraction {u : A ⊗[k] A}
    (hu : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] w))
    (h1 : LinearMap.mul' k A u = 1) (N : Submodule A M) (p : Module.End k M)
    (hpN : ∀ m, p m ∈ N) (hp : ∀ n ∈ N, p n = n) :
    ∃ f : M →ₗ[A] N, ∀ n : N, f n = n := by
  let g : M →ₗ[A] M :=
    { toFun := averaged p u
      map_add' := fun m m' => map_add _ m m'
      map_smul' := fun a m => by
        rw [RingHom.id_apply, ← averaged_mul_one_tmul, ← hu a, averaged_tmul_one_mul] }
  refine ⟨g.codRestrict N (averaged_mem p N hpN u), fun n => Subtype.ext ?_⟩
  change averaged p u n = n
  rw [averaged_apply_of_mem p N hp u n.2, h1, one_smul]

/-- In the situation of `exists_linear_retraction`, the submodule `N` has a complement. -/
theorem exists_isCompl_of_central {u : A ⊗[k] A}
    (hu : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] w))
    (h1 : LinearMap.mul' k A u = 1) (N : Submodule A M) (p : Module.End k M)
    (hpN : ∀ m, p m ∈ N) (hp : ∀ n ∈ N, p n = n) :
    ∃ Q : Submodule A M, IsCompl N Q := by
  obtain ⟨f, hf⟩ := exists_linear_retraction hu h1 N p hpN hp
  exact ⟨LinearMap.ker f, LinearMap.isCompl_of_proj hf⟩

end Averaging

section Field

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M]

/-- Over a field `k`, if some `u = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` satisfies
`(w ⊗ 1) * u = u * (1 ⊗ w)` for all `w` and `∑ xᵢ yᵢ = 1`, then every `A`-module is
semisimple. -/
theorem isSemisimpleModule_of_central {u : A ⊗[k] A}
    (hu : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] w))
    (h1 : LinearMap.mul' k A u = 1) : IsSemisimpleModule A M := by
  refine (isSemisimpleModule_iff A M).2 ⟨fun N => ?_⟩
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (N.restrictScalars k)
  refine exists_isCompl_of_central hu h1 N ((N.restrictScalars k).projection Q hQ)
    (fun m => ?_) (fun n hn => ?_)
  · rw [← Submodule.coe_projectionOnto_apply]
    exact ((N.restrictScalars k).projectionOnto Q hQ m).2
  · rw [← Submodule.coe_projectionOnto_apply,
      Submodule.projectionOnto_apply_of_mem_left hQ (x := n) hn]

end Field

/-! ## The tensor `1 ⊗ ε + ε ⊗ 1` of the dual numbers -/

section Criterion

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

end Criterion

section SquareZero

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

end SquareZero

namespace DualNumberWitness

variable (k : Type*) [CommRing k]

variable {k}

end DualNumberWitness

/-! ## Algebras with surjective structure map -/

namespace QuotientWitness

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

end QuotientWitness

end Frobenius
