/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Separable algebras: semisimplicity, permanence properties, and the classical characterisation
over a field.
-/
public import CatLib.RingTheory.Frobenius.Separable
public import CatLib.RingTheory.Frobenius.TensorSquare
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.RingTheory.TensorProduct.Free

@[expose] public section
/-! # Separable algebras: semisimplicity, permanence, classical separability -/

open scoped TensorProduct
universe u v

namespace Frobenius

/-! ## Separable algebras over a field are semisimple -/

/-- Every module over a separable algebra over a field is semisimple. -/
theorem IsSeparableAlgebra.isSemisimpleModule {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : IsSeparableAlgebra k A) (M : Type*) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] : IsSemisimpleModule A M := by
  obtain ⟨u, hu, h1⟩ := h
  exact isSemisimpleModule_of_central hu h1

/-- A separable algebra over a field is a semisimple ring. -/
theorem IsSeparableAlgebra.isSemisimpleRing {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (h : IsSeparableAlgebra k A) : IsSemisimpleRing A :=
  h.isSemisimpleModule A

/-! ## Permanence properties of separable algebras -/

namespace IsSeparableAlgebra

section Tower

variable {k K A B : Type*} [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]

/-- Separability passes along an algebra map `φ : A → B` to an algebra `B` over a commutative
`k`-algebra `K`, provided `B` is spanned over `K` by the image of `φ`. -/
theorem of_span_range_eq_top (φ : A →ₐ[k] B) (hφ : Submodule.span K (Set.range φ) = ⊤)
    (h : IsSeparableAlgebra k A) : IsSeparableAlgebra K B := by
  obtain ⟨e, hc, he⟩ := h
  exact ⟨tensorTower K φ e, tensorTower_central K φ hφ hc, by
    rw [mul'_tensorTower, he, map_one]⟩

end Tower

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A quotient algebra of a separable algebra is separable. -/
theorem of_surjective {B : Type*} [Ring B] [Algebra k B] (f : A →ₐ[k] B)
    (hf : Function.Surjective f) (h : IsSeparableAlgebra k A) : IsSeparableAlgebra k B :=
  h.of_span_range_eq_top f (by rw [hf.range_eq, Submodule.span_univ])

/-- Separability is invariant under isomorphism of algebras. -/
theorem of_algEquiv {B : Type*} [Ring B] [Algebra k B] (f : A ≃ₐ[k] B)
    (h : IsSeparableAlgebra k A) : IsSeparableAlgebra k B :=
  h.of_surjective f.toAlgHom f.surjective

/-- A finite product of separable algebras is separable. -/
theorem pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]
    (h : ∀ i, IsSeparableAlgebra k (A i)) : IsSeparableAlgebra k (Π i, A i) := by
  classical
  cases nonempty_fintype ι
  choose e hc he using h
  exact ⟨piTensor e, piTensor_central hc, mul'_piTensor he⟩

/-- Descent of separability: if `K ⊗[k] A` is separable over `K` and the unit of the
`k`-algebra `K` splits off, by a `k`-linear map `ρ : K → k` with `ρ 1 = 1`, then `A` is
separable over `k`. -/
theorem of_baseChange {K : Type*} [CommRing K] [Algebra k K] (ρ : K →ₗ[k] k) (hρ : ρ 1 = 1)
    (h : IsSeparableAlgebra K (K ⊗[k] A)) : IsSeparableAlgebra k A := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨descend ρ u, descend_central ρ hc, mul'_descend_eq_one ρ hρ hu⟩

end IsSeparableAlgebra

/-! ## Separable algebras over a field -/

namespace IsSeparableAlgebra

/-- Over an algebraically closed field, every finite-dimensional semisimple algebra is
separable: it is a finite product of matrix algebras. -/
theorem of_isSemisimpleRing_of_isAlgClosed (F R : Type*) [Field F] [IsAlgClosed F] [Ring R]
    [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R] : IsSeparableAlgebra F R := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F R
  refine of_algEquiv e.symm (pi fun i => ?_)
  have : NeZero (d i) := hd i
  exact ⟨MatrixWitness.sepElement F (Fin (d i)) 0, MatrixWitness.sepElement_central 0,
    MatrixWitness.mul'_sepElement 0⟩

end IsSeparableAlgebra

/-! ## Separable algebras over a perfect field -/

section GaloisDescent

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]

/-- The coordinates of `(σ ⊗ id) w` in a base-changed basis are the images under `σ` of the
coordinates of `w`. -/
theorem basis_repr_map_algEquiv {ι : Type*} (b : Module.Basis ι k V) (σ : K ≃ₐ[k] K)
    (w : K ⊗[k] V) (i : ι) :
    (Algebra.TensorProduct.basis K b).repr (TensorProduct.map σ.toLinearMap LinearMap.id w) i =
      σ ((Algebra.TensorProduct.basis K b).repr w i) := by
  induction w using TensorProduct.inductionOn with
  | tmul c v => simp [Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp [hx, hy]

/-- Galois descent for subspaces, in the form of the minimal support argument: a nonzero
`K`-subspace of `K ⊗[k] V` stable under the Galois group of a Galois extension `K / k` contains
a nonzero vector `1 ⊗ v`. -/
theorem exists_ne_zero_one_tmul_mem_of_galois_stable [IsGalois k K] (W : Submodule K (K ⊗[k] V))
    (hW : ∀ (σ : K ≃ₐ[k] K), ∀ w ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id w ∈ W)
    (hne : W ≠ ⊥) : ∃ v : V, v ≠ 0 ∧ (1 : K) ⊗ₜ[k] v ∈ W := by
  classical
  let b := Module.Free.chooseBasis k V
  set B := Algebra.TensorProduct.basis K b with hB
  have key : ∀ n : ℕ, ∀ w ∈ W, w ≠ 0 → (B.repr w).support.card ≤ n →
      ∃ v : V, v ≠ 0 ∧ (1 : K) ⊗ₜ[k] v ∈ W := by
    intro n
    induction n with
    | zero =>
      intro w _ hw0 hcard
      refine absurd ?_ hw0
      have h1 : (B.repr w).support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      exact B.repr.map_eq_zero_iff.mp (Finsupp.support_eq_empty.mp h1)
    | succ n ih =>
      intro w hw hw0 hcard
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, B.repr w i₀ ≠ 0 := by
        by_contra h
        exact hw0 (B.repr.map_eq_zero_iff.mp
          (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩))
      have hw'W : (B.repr w i₀)⁻¹ • w ∈ W := W.smul_mem _ hw
      have hrepr' : ∀ i, B.repr ((B.repr w i₀)⁻¹ • w) i = (B.repr w i₀)⁻¹ * B.repr w i := by
        intro i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h1 : B.repr ((B.repr w i₀)⁻¹ • w) i₀ = 1 := by
        rw [hrepr', inv_mul_cancel₀ hi₀]
      have hw'0 : (B.repr w i₀)⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hi₀) hw0
      generalize (B.repr w i₀)⁻¹ • w = w' at hw'W hrepr' h1 hw'0
      by_cases hfix : ∀ σ : K ≃ₐ[k] K, TensorProduct.map σ.toLinearMap LinearMap.id w' = w'
      · have hcoef : ∀ i, ∃ d : k, algebraMap k K d = B.repr w' i := fun i =>
          (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr w' i)).mpr fun σ => by
            rw [← basis_repr_map_algEquiv b σ w' i, hfix σ]
        choose d hd using hcoef
        have hv : (1 : K) ⊗ₜ[k] (∑ i ∈ (B.repr w').support, d i • b i) = w' := by
          conv_rhs => rw [← B.linearCombination_repr w', Finsupp.linearCombination_apply,
            Finsupp.sum]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hd i, hB, Algebra.TensorProduct.basis_apply, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]
        refine ⟨_, ?_, hv ▸ hw'W⟩
        intro h0
        rw [h0, TensorProduct.tmul_zero] at hv
        exact hw'0 hv.symm
      · obtain ⟨σ, hσ⟩ := not_forall.mp hfix
        have hui : ∀ i, B.repr (TensorProduct.map σ.toLinearMap LinearMap.id w' - w') i =
            σ (B.repr w' i) - B.repr w' i := by
          intro i
          rw [map_sub, Finsupp.sub_apply, basis_repr_map_algEquiv]
        refine ih _ (W.sub_mem (hW σ w' hw'W) hw'W) (sub_ne_zero.mpr hσ) ?_
        have hsub : (B.repr (TensorProduct.map σ.toLinearMap LinearMap.id w' - w')).support ⊆
            (B.repr w).support.erase i₀ := by
          intro i hi
          rw [Finsupp.mem_support_iff, hui] at hi
          rw [Finset.mem_erase, Finsupp.mem_support_iff]
          refine ⟨?_, fun h0 => hi ?_⟩
          · rintro rfl
            exact hi (by rw [h1, map_one, sub_self])
          · rw [hrepr', h0, mul_zero, map_zero, sub_self]
        calc _ ≤ ((B.repr w).support.erase i₀).card := Finset.card_le_card hsub
          _ = (B.repr w).support.card - 1 :=
            Finset.card_erase_of_mem (Finsupp.mem_support_iff.mpr hi₀)
          _ ≤ n := by omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hne
  exact key _ w hw hw0 le_rfl

end GaloisDescent

section Semisimple

variable (k K A : Type*) [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]

/-- A finite-dimensional semisimple algebra over a field `k` stays semisimple after base change
along a Galois extension `K / k`: the Jacobson radical of `K ⊗[k] A` is stable under the Galois
group, so if nonzero it would contain a nonzero `1 ⊗ a`, and such an `a` generates a nil left
ideal of `A`. -/
theorem isSemisimpleRing_tensorProduct_of_isGalois [IsGalois k K] [Module.Finite k A]
    [IsSemisimpleRing A] : IsSemisimpleRing (K ⊗[k] A) := by
  have : IsArtinianRing (K ⊗[k] A) := IsArtinianRing.of_finite K _
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  by_contra hJ
  obtain ⟨a, ha0, haJ⟩ := exists_ne_zero_one_tmul_mem_of_galois_stable
    ((Ring.jacobson (K ⊗[k] A)).restrictScalars K) (fun σ w hw => by
      have hmap := Ring.map_jacobson_le
        (f := ((Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv :
          K ⊗[k] A →+* K ⊗[k] A))
      exact hmap (Submodule.mem_map_of_mem hw)) (fun h => hJ (by
      rw [eq_bot_iff] at h ⊢
      exact h))
  replace haJ : (1 : K) ⊗ₜ[k] a ∈ Ring.jacobson (K ⊗[k] A) := haJ
  refine ha0 ((Submodule.mem_bot A).mp (IsSemisimpleRing.jacobson_eq_bot A ▸ ?_))
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro m hm
  by_contra ham
  obtain ⟨y, x, hx, hyx⟩ := Ideal.IsMaximal.exists_inv hm ham
  have hnil : IsNilpotent (y * a) := by
    obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson (K ⊗[k] A)))
    refine ⟨n, ?_⟩
    have h1 : (1 : K) ⊗ₜ[k] (y * a) ∈ Ring.jacobson (K ⊗[k] A) := by
      have h : (1 : K) ⊗ₜ[k] (y * a) = ((1 : K) ⊗ₜ[k] y) * ((1 : K) ⊗ₜ[k] a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [h]
      exact Ideal.mul_mem_left _ _ haJ
    have h2 := Ideal.pow_mem_pow h1 n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot, Algebra.TensorProduct.tmul_pow, one_pow] at h2
    exact Algebra.TensorProduct.includeRight_injective (R := k) (A := K) (B := A)
      (algebraMap k K).injective (by simpa using h2)
  have hunit : IsUnit x := by
    rw [← eq_sub_iff_add_eq'] at hyx
    rw [hyx]
    exact hnil.isUnit_one_sub
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hunit)

end Semisimple

namespace IsSeparableAlgebra

/-- Over a perfect field, every finite-dimensional semisimple algebra is separable: the
algebraic closure is a Galois extension, the base change to it is semisimple, hence separable,
and separability descends. -/
theorem of_isSemisimpleRing_of_perfectField (F R : Type*) [Field F] [PerfectField F] [Ring R]
    [Algebra F R] [IsSemisimpleRing R] [FiniteDimensional F R] : IsSeparableAlgebra F R := by
  have hss : IsSemisimpleRing (AlgebraicClosure F ⊗[F] R) :=
    isSemisimpleRing_tensorProduct_of_isGalois F (AlgebraicClosure F) R
  have hsep : IsSeparableAlgebra (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] R) :=
    of_isSemisimpleRing_of_isAlgClosed _ _
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F (AlgebraicClosure F)).injective)
  exact of_baseChange ρ (by simpa using LinearMap.congr_fun hρ 1) hsep

end IsSeparableAlgebra

end Frobenius
