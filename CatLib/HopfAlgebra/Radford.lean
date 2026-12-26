/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Integrals and the antipode: the identities behind the Frobenius structure of a Hopf algebra with
integrals, and Radford's formula for the Nakayama automorphism.
-/
public import CatLib.HopfAlgebra.LarsonSweedler

@[expose] public section
/-! # Integrals and the antipode; Radford's formula -/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section Semiring

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- Convolution of the identity with a linear map `f : H → H`, for a chosen expression
`Δ x = ∑ aᵢ ⊗ bᵢ`: `(id * f) x = ∑ aᵢ * f bᵢ`. -/
theorem id_convMul_apply {ι : Type*} (f : H →ₗ[k] H) {x : H} (s : Finset ι) (a b : ι → H)
    (hx : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul x) :
    (toConv LinearMap.id * toConv f : WithConv (H →ₗ[k] H)) x = ∑ i ∈ s, a i * f (b i) := by
  rw [LinearMap.convMul_apply, ← hx]
  simp

/-- Convolution of the antipode with a linear map `f : H → H`, for a chosen expression
`Δ x = ∑ aᵢ ⊗ bᵢ`: `(S * f) x = ∑ S aᵢ * f bᵢ`. -/
theorem antipode_convMul_apply {ι : Type*} (f : H →ₗ[k] H) {x : H} (s : Finset ι) (a b : ι → H)
    (hx : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul x) :
    (toConv (antipode k) * toConv f : WithConv (H →ₗ[k] H)) x =
      ∑ i ∈ s, antipode k (a i) * f (b i) := by
  rw [LinearMap.convMul_apply, ← hx]
  simp

/-- Let `φ` be a left integral on a Hopf algebra `H`: `∑ φ z₂ • z₁ = φ z • 1` for all `z`. Then
`∑ φ (x * y₂) • y₁ = ∑ φ (x₂ * y) • S x₁` for all `x` and `y`. -/
theorem sum_leftIntegralOn_mul {φ : H →ₗ[k] k}
    (hφ : ∀ z : H, TensorProduct.rid k H (φ.lTensor H (comul z)) = φ z • (1 : H))
    {ι κ : Type*} {x y : H} (s : Finset ι) (a b : ι → H) (t : Finset κ) (c d : κ → H)
    (hx : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul x) (hy : ∑ j ∈ t, c j ⊗ₜ[k] d j = comul y) :
    ∑ j ∈ t, φ (x * d j) • c j = ∑ i ∈ s, φ (b i * y) • antipode k (a i) := by
  set A : H →ₗ[k] H :=
    ∑ j ∈ t, LinearMap.toSpanSingleton k H (c j) ∘ₗ φ ∘ₗ LinearMap.mulRight k (d j) with hA
  set B : H →ₗ[k] H := Algebra.linearMap k H ∘ₗ φ ∘ₗ LinearMap.mulRight k y with hB
  have h1 : toConv LinearMap.id * toConv A = toConv B := by
    ext z
    rw [id_convMul_apply A _ _ _ (ℛ k z).eq]
    have h := hφ (z * y)
    rw [Bialgebra.comul_mul, ← hy, ← (ℛ k z).eq] at h
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    simp only [hA, hB, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.toSpanSingleton_apply, Algebra.linearMap_apply,
      Finset.mul_sum, mul_smul_comm, Algebra.algebraMap_eq_smul_one]
    rw [Finset.sum_comm]
    exact h
  have h2 : toConv A = toConv (antipode k) * toConv B := by
    rw [← h1, ← mul_assoc, LinearMap.antipode_mul_id, one_mul]
  have h3 : A x = (toConv (antipode k) * toConv B : WithConv (H →ₗ[k] H)) x := by
    rw [← h2]
  rw [antipode_convMul_apply B s a b hx] at h3
  simpa [hA, hB, Algebra.algebraMap_eq_smul_one] using h3

/-- Let `φ` be a left integral on a Hopf algebra `H` and `Λ` a left integral in `H`, with
`Δ Λ = ∑ cⱼ ⊗ dⱼ`. Then `∑ φ (x * dⱼ) • cⱼ = φ Λ • S x` for all `x`. -/
theorem sum_leftIntegralOn_mul_leftIntegral {φ : H →ₗ[k] k}
    (hφ : ∀ z : H, TensorProduct.rid k H (φ.lTensor H (comul z)) = φ z • (1 : H)) {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) {κ : Type*} (t : Finset κ) (c d : κ → H)
    (hc : ∑ j ∈ t, c j ⊗ₜ[k] d j = comul Λ) (x : H) :
    ∑ j ∈ t, φ (x * d j) • c j = φ Λ • antipode k x := by
  rw [sum_leftIntegralOn_mul hφ _ _ _ t c d (ℛ k x).eq hc]
  simp only [hΛ, map_smul, smul_eq_mul, mul_comm _ (φ Λ), mul_smul, ← Finset.smul_sum]
  congr 1
  simp only [← map_smul, ← map_sum]
  congr 1
  have h := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k x))
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h

/-- Let `φ` be a left integral on a Hopf algebra `H` and let `Λ` in `H`, with
`Δ Λ = ∑ cⱼ ⊗ dⱼ`, satisfy `Λ * y = α y • Λ` for all `y`. Then, for `Δ y = ∑ aᵢ ⊗ bᵢ`,
`∑ φ (dⱼ * y) • S cⱼ = φ Λ • ∑ α bᵢ • aᵢ`. -/
theorem sum_leftIntegralOn_leftIntegral_mul {φ : H →ₗ[k] k}
    (hφ : ∀ z : H, TensorProduct.rid k H (φ.lTensor H (comul z)) = φ z • (1 : H)) {Λ : H}
    {α : H → k} (hα : ∀ y : H, Λ * y = α y • Λ) {ι κ : Type*} {y : H} (s : Finset ι)
    (a b : ι → H) (t : Finset κ) (c d : κ → H) (hy : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul y)
    (hc : ∑ j ∈ t, c j ⊗ₜ[k] d j = comul Λ) :
    ∑ j ∈ t, φ (d j * y) • antipode k (c j) = φ Λ • ∑ i ∈ s, α (b i) • a i := by
  rw [← sum_leftIntegralOn_mul hφ t c d s a b hc hy]
  simp only [hα, map_smul, smul_eq_mul, mul_comm _ (φ Λ), mul_smul, ← Finset.smul_sum]

end Semiring

section CommTarget

variable {k H A : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [CommSemiring A]
  [Algebra k A]

/-- An algebra homomorphism from a Hopf algebra to a commutative algebra does not see the square
of the antipode: `f (S (S x)) = f x`. -/
theorem algHom_antipode_antipode (f : H →ₐ[k] A) (x : H) :
    f (antipode k (antipode k x)) = f x := by
  set g : H →ₐ[k] A := AlgHom.ofLinearMap (f.toLinearMap ∘ₗ antipode k) (by simp)
    (fun x y => by simp [antipode_mul_antidistrib, mul_comm]) with hg
  have h1 : toConv (g.toLinearMap ∘ₗ antipode k) * toConv g.toLinearMap = 1 :=
    toConv_comp_antipode_mul g
  have h2 : toConv g.toLinearMap * toConv f.toLinearMap = 1 := toConv_comp_antipode_mul f
  have h3 := left_inv_eq_right_inv h1 h2
  exact LinearMap.congr_fun (WithConv.toConv_injective h3) x

/-- The map `x ↦ ∑ α x₂ • x₁` attached to a character `α` of a Hopf algebra commutes with the
square of the antipode. -/
theorem rid_lTensor_comul_antipode_antipode (α : H →ₐ[k] k) (x : H) :
    TensorProduct.rid k H (α.toLinearMap.lTensor H (comul (antipode k (antipode k x)))) =
      antipode k (antipode k (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x)))) := by
  rw [comul_antipode_eq_sum _ _ _ (comul_antipode_eq_sum _ _ _ (ℛ k x).eq.symm),
    ← (ℛ k x).eq]
  simp [algHom_antipode_antipode]

end CommTarget

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- For a nonzero left integral `σ` on a finite-dimensional Hopf algebra `H` over a field, the
map `h ↦ σ (· * h)` is a bijection from `H` to its dual. -/
theorem leftIntegralOn_mulRight_bijective {σ : Module.Dual k H} (hσ0 : σ ≠ 0)
    (hσ : ∀ z : H, TensorProduct.rid k H (σ.lTensor H (comul z)) = σ z • (1 : H)) :
    Function.Bijective ((LinearMap.mul k H).compr₂ σ).flip := by
  have h0 : σ ∘ₗ antipode k ≠ 0 := fun h => hσ0 (comp_antipode_injective (by simpa using h))
  have hB := mulLeft_apply_bijective h0 (rightIntegralOn_comp_antipode hσ)
  have hinj : Function.Injective ((LinearMap.mul k H).compr₂ σ).flip := by
    intro w w' h
    obtain ⟨v, rfl⟩ := (antipode_bijective k H).2 w
    obtain ⟨v', rfl⟩ := (antipode_bijective k H).2 w'
    congr 1
    apply hB.1
    ext x
    have h1 := LinearMap.congr_fun h (antipode k x)
    simpa [antipode_mul_antidistrib] using h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- **Radford's formula** for the Nakayama automorphism of a left integral. Let `σ` be a left
integral on a finite-dimensional Hopf algebra `H` over a field and let `α` be the distinguished
character of `H`: `Λ * x = α x • Λ` for a nonzero left integral `Λ` in `H`. Then
`σ ((∑ α x₂ • x₁) * y) = σ (y * S (S x))` for all `x` and `y`. -/
theorem leftIntegralOn_mul_comm {σ : Module.Dual k H}
    (hσ : ∀ z : H, TensorProduct.rid k H (σ.lTensor H (comul z)) = σ z • (1 : H)) {Λ : H}
    (hΛ0 : Λ ≠ 0) (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) {α : H →ₐ[k] k}
    (hα : ∀ x : H, Λ * x = α x • Λ) (x y : H) :
    σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x)) * y) =
      σ (y * antipode k (antipode k x)) := by
  by_cases hσ0 : σ = 0
  · simp [hσ0]
  have hc : σ Λ ≠ 0 := leftIntegralOn_apply_leftIntegral_ne_zero hσ0 hσ hΛ0 hΛ
  set E : Module.Dual k H →ₗ[k] H := ∑ j ∈ (ℛ k Λ).index,
    LinearMap.toSpanSingleton k H (antipode k ((ℛ k Λ).left j)) ∘ₗ
      LinearMap.applyₗ ((ℛ k Λ).right j) with hE
  have hEP : ∀ w : H, E ((LinearMap.mul k H).compr₂ σ w) = σ Λ • antipode k (antipode k w) := by
    intro w
    have h := congrArg (antipode k) (sum_leftIntegralOn_mul_leftIntegral hσ hΛ _ _ _ (ℛ k Λ).eq w)
    simpa [hE] using h
  have hEQ : ∀ w : H, E (((LinearMap.mul k H).compr₂ σ).flip w) =
      σ Λ • TensorProduct.rid k H (α.toLinearMap.lTensor H (comul w)) := by
    intro w
    have h := sum_leftIntegralOn_leftIntegral_mul hσ hα _ _ _ _ _ _ (ℛ k w).eq (ℛ k Λ).eq
    rw [← (ℛ k w).eq]
    simpa [hE] using h
  have hEsurj : Function.Surjective E := by
    intro z
    obtain ⟨w, rfl⟩ := (antipode_bijective k H).2 z
    obtain ⟨w, rfl⟩ := (antipode_bijective k H).2 w
    exact ⟨(σ Λ)⁻¹ • (LinearMap.mul k H).compr₂ σ w, by
      rw [map_smul, hEP, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  have hEinj : Function.Injective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq).mpr hEsurj
  have key : (LinearMap.mul k H).compr₂ σ
      (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x))) =
      ((LinearMap.mul k H).compr₂ σ).flip (antipode k (antipode k x)) := by
    apply hEinj
    rw [hEP, hEQ, rid_lTensor_comul_antipode_antipode]
  exact LinearMap.congr_fun key y

/-- On a finite-dimensional Hopf algebra `H` over a field in which some nonzero left integral is
also a right integral, every left integral `σ` on `H` satisfies `σ (x * y) = σ (y * S (S x))`. -/
theorem leftIntegralOn_mul_comm_of_rightIntegral {σ : Module.Dual k H}
    (hσ : ∀ z : H, TensorProduct.rid k H (σ.lTensor H (comul z)) = σ z • (1 : H)) {Λ : H}
    (hΛ0 : Λ ≠ 0) (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hΛr : ∀ x : H, Λ * x = counit (R := k) x • Λ) (x y : H) :
    σ (x * y) = σ (y * antipode k (antipode k x)) := by
  have h := leftIntegralOn_mul_comm hσ hΛ0 hΛ (α := Bialgebra.counitAlgHom k H) hΛr x y
  simpa using h

/-- On a finite-dimensional Hopf algebra `H` over a field in which some nonzero left integral is
also a right integral, every right integral `φ` on `H` satisfies `φ (x * y) = φ (S (S y) * x)`. -/
theorem rightIntegralOn_mul_comm_of_rightIntegral {φ : Module.Dual k H}
    (hφ : ∀ z : H, TensorProduct.lid k H (φ.rTensor H (comul z)) = φ z • (1 : H)) {Λ : H}
    (hΛ0 : Λ ≠ 0) (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hΛr : ∀ x : H, Λ * x = counit (R := k) x • Λ) (x y : H) :
    φ (x * y) = φ (antipode k (antipode k y) * x) := by
  obtain ⟨x', rfl⟩ := (antipode_bijective k H).2 x
  obtain ⟨y', rfl⟩ := (antipode_bijective k H).2 y
  have h := leftIntegralOn_mul_comm_of_rightIntegral (leftIntegralOn_comp_antipode hφ) hΛ0 hΛ
    hΛr y' x'
  simpa [antipode_mul_antidistrib] using h

end Field

end Hopf
