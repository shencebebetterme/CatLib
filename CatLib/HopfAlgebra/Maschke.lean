/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Semisimplicity of Hopf algebras: Maschke's theorem (a Hopf algebra over a field is a semisimple
ring exactly when it has a left integral of counit `1`), the integrals of a finite free Hopf
algebra given by traces, and Radford's trace formula.
-/
public import CatLib.RingTheory.Frobenius.TensorSquare
public import CatLib.HopfAlgebra.LarsonSweedler
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section
/-! # Maschke's theorem for Hopf algebras, and integrals from traces -/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section Casimir

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- `(id ⊗ S) ((x ⊗ y) * w) = (x ⊗ 1) * (id ⊗ S) w * (1 ⊗ S y)` in `H ⊗ H`. -/
theorem lTensor_antipode_tmul_mul (x y : H) (w : H ⊗[k] H) :
    (antipode k).lTensor H ((x ⊗ₜ[k] y) * w) =
      (x ⊗ₜ[k] (1 : H)) * (antipode k).lTensor H w * ((1 : H) ⊗ₜ[k] antipode k y) := by
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp [antipode_mul_antidistrib]
  | add w₁ w₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, add_mul]

/-- For a left integral `Λ` in a Hopf algebra, the tensor `u = ∑ Λ₁ ⊗ S Λ₂` satisfies
`(h ⊗ 1) * u = u * (1 ⊗ h)` for every `h`. -/
theorem tmul_one_mul_lTensor_antipode_comul {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h : H) :
    (h ⊗ₜ[k] (1 : H)) * (antipode k).lTensor H (comul Λ) =
      (antipode k).lTensor H (comul Λ) * ((1 : H) ⊗ₜ[k] h) := by
  set u : H ⊗[k] H := (antipode k).lTensor H (comul Λ) with hu
  let a : H →ₗ[k] H ⊗[k] H := LinearMap.mulRight k u ∘ₗ
    (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap
  let c : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  let e : H →ₗ[k] H ⊗[k] H := LinearMap.toSpanSingleton k _ u ∘ₗ counit
  have hbc : toConv (c.toLinearMap ∘ₗ antipode k) * toConv c.toLinearMap = 1 :=
    toConv_comp_antipode_mul c
  have hab : toConv a * toConv (c.toLinearMap ∘ₗ antipode k) = toConv e := by
    ext x
    rw [(ℛ k x).convMul_apply]
    have h1 := lTensor_antipode_tmul_mul (k := k) (H := H)
    have h2 : (antipode k).lTensor H (comul (R := k) (x * Λ)) = counit (R := k) x • u := by
      rw [hΛ x, map_smul, map_smul]
    rw [Bialgebra.comul_mul, ← (ℛ k x).eq, Finset.sum_mul, map_sum] at h2
    simp only [h1] at h2
    simpa [a, c, e] using h2
  have hac : toConv a = toConv e * toConv c.toLinearMap := by
    rw [← hab, mul_assoc, hbc, mul_one]
  have h3 := congrArg (fun f => f.ofConv h) hac
  rw [(ℛ k h).convMul_apply] at h3
  have h4 : ∀ i ∈ (ℛ k h).index, e ((ℛ k h).left i) * c.toLinearMap ((ℛ k h).right i) =
      u * ((1 : H) ⊗ₜ[k] (counit (R := k) ((ℛ k h).left i) • (ℛ k h).right i)) := by
    intro i _
    simp [e, c]
  rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, ← tmul_sum, sum_counit_smul] at h3
  simpa [a] using h3

/-- For any `Λ` in a Hopf algebra, the tensor `u = ∑ Λ₁ ⊗ S Λ₂` multiplies to `ε Λ • 1`. -/
theorem mul'_lTensor_antipode_comul (Λ : H) :
    LinearMap.mul' k H ((antipode k).lTensor H (comul Λ)) = counit (R := k) Λ • (1 : H) := by
  rw [mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one]

/-- A Hopf algebra with a left integral of counit `1` is a separable algebra: the tensor
`u = ∑ Λ₁ ⊗ S Λ₂` satisfies `(w ⊗ 1) * u = u * (1 ⊗ w)` for all `w` and multiplies to `1`. -/
theorem exists_central_tensor_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1) :
    ∃ u : H ⊗[k] H, (∀ w : H, (w ⊗ₜ[k] (1 : H)) * u = u * ((1 : H) ⊗ₜ[k] w)) ∧
      LinearMap.mul' k H u = 1 :=
  ⟨_, tmul_one_mul_lTensor_antipode_comul hΛ, by
    rw [mul'_lTensor_antipode_comul, h1, one_smul]⟩

end Casimir

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- **Maschke's theorem for Hopf algebras.** If a Hopf algebra `H` over a field has a left
integral of counit `1`, every `H`-module is semisimple. -/
theorem isSemisimpleModule_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1)
    (M : Type*) [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] :
    IsSemisimpleModule H M := by
  obtain ⟨u, hu, hu1⟩ := exists_central_tensor_of_integral hΛ h1
  exact Frobenius.isSemisimpleModule_of_central hu hu1

/-- **Maschke's theorem for Hopf algebras.** A Hopf algebra over a field with a left integral
of counit `1` is a semisimple ring. -/
theorem isSemisimpleRing_of_integral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1) :
    IsSemisimpleRing H :=
  isSemisimpleModule_of_integral hΛ h1 H

/-- A Hopf algebra over a field with a left integral of non-zero counit is a semisimple
ring. -/
theorem isSemisimpleRing_of_integral_of_counit_ne_zero {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h0 : counit (R := k) Λ ≠ 0) :
    IsSemisimpleRing H := by
  refine isSemisimpleRing_of_integral (k := k) (Λ := (counit (R := k) Λ)⁻¹ • Λ) (fun x => ?_) ?_
  · rw [mul_smul_comm, hΛ x, smul_comm]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]

end Field

section Augmented

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A semisimple ring `A` with an algebra homomorphism `ε : A → k` has a left integral of
counit `1`: an element `Λ` with `x * Λ = ε x • Λ` for all `x` and `ε Λ = 1`. It spans a
complement of the kernel of `ε` among the left ideals. -/
theorem exists_left_integral_of_isSemisimpleRing [IsSemisimpleRing A] (ε : A →ₐ[k] k) :
    ∃ Λ : A, (∀ x : A, x * Λ = ε x • Λ) ∧ ε Λ = 1 := by
  obtain ⟨I, hI⟩ := exists_isCompl (RingHom.ker (ε : A →+* k) : Ideal A)
  obtain ⟨n, hn, Λ, hΛ, h1⟩ := Submodule.mem_sup.1
    (hI.sup_eq_top ▸ Submodule.mem_top : (1 : A) ∈ RingHom.ker (ε : A →+* k) ⊔ I)
  have hn0 : ε n = 0 := hn
  have hε : ε Λ = 1 := by
    have := congrArg ε h1
    rwa [map_add, hn0, zero_add, map_one] at this
  refine ⟨Λ, fun x => ?_, hε⟩
  have hmem : x * Λ - ε x • Λ ∈ (RingHom.ker (ε : A →+* k) ⊓ I : Ideal A) := by
    refine ⟨?_, ?_⟩
    · change ε (x * Λ - ε x • Λ) = 0
      rw [map_sub, map_mul, map_smul, hε, smul_eq_mul, sub_self]
    · refine I.sub_mem (I.mul_mem_left x hΛ) ?_
      rw [← algebraMap_smul A (ε x) Λ]
      exact I.smul_mem _ hΛ
  rw [hI.inf_eq_bot] at hmem
  exact sub_eq_zero.1 hmem

/-- A semisimple ring `A` with an algebra homomorphism `ε : A → k` has a right integral of
counit `1`: an element `Λ` with `Λ * x = ε x • Λ` for all `x` and `ε Λ = 1`. -/
theorem exists_right_integral_of_isSemisimpleRing [IsSemisimpleRing A] (ε : A →ₐ[k] k) :
    ∃ Λ : A, (∀ x : A, Λ * x = ε x • Λ) ∧ ε Λ = 1 := by
  let ε' : Aᵐᵒᵖ →ₐ[k] k := ((AlgEquiv.toOpposite k k).symm : kᵐᵒᵖ →ₐ[k] k).comp ε.op
  obtain ⟨Λ, hΛ, h1⟩ := exists_left_integral_of_isSemisimpleRing ε'
  refine ⟨Λ.unop, fun x => ?_, ?_⟩
  · have := congrArg MulOpposite.unop (hΛ (MulOpposite.op x))
    simpa [ε'] using this
  · simpa [ε'] using h1

/-- A semisimple ring `A` with an algebra homomorphism `ε : A → k` has a two-sided integral of
counit `1`: an element `Λ` with `x * Λ = ε x • Λ = Λ * x` for all `x` and `ε Λ = 1`. -/
theorem exists_integral_of_isSemisimpleRing [IsSemisimpleRing A] (ε : A →ₐ[k] k) :
    ∃ Λ : A, (∀ x : A, x * Λ = ε x • Λ) ∧ (∀ x : A, Λ * x = ε x • Λ) ∧ ε Λ = 1 := by
  obtain ⟨Λ, hΛ, h1⟩ := exists_left_integral_of_isSemisimpleRing ε
  obtain ⟨Λ', hΛ', h1'⟩ := exists_right_integral_of_isSemisimpleRing ε
  have e1 := hΛ Λ'
  have e2 := hΛ' Λ
  rw [h1', one_smul] at e1
  rw [h1, one_smul] at e2
  have h : Λ = Λ' := e1.symm.trans e2
  subst h
  exact ⟨Λ, hΛ, hΛ', h1⟩

end Augmented

section EvalLeft

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- For a linear form `φ` on `H`, the endomorphism `a ↦ ∑ φ(a₁) a₂` of `H`, which applies `φ`
to the left leg of the coproduct; it is linear in `φ`. -/
noncomputable def evalLeft : (H →ₗ[k] k) →ₗ[k] H →ₗ[k] H where
  toFun φ := (TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ comul
  map_add' φ ψ := by
    ext a
    simp [LinearMap.rTensor_add]
  map_smul' c φ := by
    ext a
    simp [LinearMap.rTensor_smul]

/-- `evalLeft φ a = (φ ⊗ id) (Δ a)`. -/
theorem evalLeft_apply (φ : H →ₗ[k] k) (a : H) :
    evalLeft φ a = TensorProduct.lid k H (φ.rTensor H (comul a)) := rfl

/-- If `Δ a = ∑ lᵢ ⊗ rᵢ` then `evalLeft φ a = ∑ φ(lᵢ) rᵢ`. -/
theorem evalLeft_eq_sum (φ : H →ₗ[k] k) {a : H} {ι : Type*} (s : Finset ι) (l r : ι → H)
    (h : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) : evalLeft φ a = ∑ i ∈ s, φ (l i) • r i := by
  rw [evalLeft_apply, ← h]
  simp

/-- Applying the counit to the left leg of the coproduct is the identity. -/
theorem evalLeft_counit : evalLeft (counit : H →ₗ[k] k) = LinearMap.id := by
  ext a
  rw [evalLeft_apply, rTensor_counit_comul]
  simp

/-- `(φ ⊗ id) ((l ⊗ r) * w) = r * (φ(l ·) ⊗ id) w` for `w` in `H ⊗ H`. -/
theorem lid_rTensor_tmul_mul (φ : H →ₗ[k] k) (l r : H) (w : H ⊗[k] H) :
    TensorProduct.lid k H (φ.rTensor H ((l ⊗ₜ[k] r) * w)) =
      r * TensorProduct.lid k H ((φ ∘ₗ LinearMap.mulLeft k l).rTensor H w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp
  | add w₁ w₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]

/-- `∑ (1 ⊗ h₁) * Δ (S h₂) = S h ⊗ 1`. -/
theorem sum_one_tmul_mul_comul_antipode (h : H) :
    ∑ i ∈ (ℛ k h).index,
        ((1 : H) ⊗ₜ[k] (ℛ k h).left i) * comul (antipode k ((ℛ k h).right i)) =
      antipode k h ⊗ₜ[k] (1 : H) := by
  set i₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  set i₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have h1 : toConv (comul : H →ₗ[k] H ⊗[k] H) =
      toConv i₁.toLinearMap * toConv i₂.toLinearMap := by
    ext c
    rw [(ℛ k c).convMul_apply]
    simp [i₁, i₂, (ℛ k c).eq]
  have h2 : toConv i₂.toLinearMap * toConv (comul ∘ₗ antipode k) =
      toConv (i₁.toLinearMap ∘ₗ antipode k) := by
    calc toConv i₂.toLinearMap * toConv (comul ∘ₗ antipode k)
        = toConv (i₁.toLinearMap ∘ₗ antipode k) * toConv i₁.toLinearMap *
            toConv i₂.toLinearMap * toConv (comul ∘ₗ antipode k) := by
          rw [toConv_comp_antipode_mul, one_mul]
      _ = toConv (i₁.toLinearMap ∘ₗ antipode k) *
            (toConv (comul : H →ₗ[k] H ⊗[k] H) * toConv (comul ∘ₗ antipode k)) := by
          rw [h1]
          simp only [mul_assoc]
      _ = toConv (i₁.toLinearMap ∘ₗ antipode k) := by
          rw [LinearMap.comul_right_inv, mul_one]
  have h3 := congrArg (fun f => f.ofConv h) h2
  simp only at h3
  rw [(ℛ k h).convMul_apply] at h3
  simpa [i₁, i₂] using h3

/-- `∑ h₁ * evalLeft φ (S h₂ * a) = evalLeft (φ (S h ·)) a`: conjugating `evalLeft φ` by the
left multiplications with the legs of `h` precomposes `φ` with the left multiplication by
`S h`. -/
theorem sum_mulLeft_comp_evalLeft_comp_mulLeft (φ : H →ₗ[k] k) (h : H) :
    ∑ i ∈ (ℛ k h).index, LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ evalLeft φ ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) =
      evalLeft (φ ∘ₗ LinearMap.mulLeft k (antipode k h)) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, evalLeft_apply,
    Bialgebra.comul_mul]
  have h1 : ∀ i ∈ (ℛ k h).index, (ℛ k h).left i * TensorProduct.lid k H (φ.rTensor H
      (comul (antipode k ((ℛ k h).right i)) * comul a)) =
      TensorProduct.lid k H (φ.rTensor H (((1 : H) ⊗ₜ[k] (ℛ k h).left i) *
        comul (antipode k ((ℛ k h).right i)) * comul a)) := by
    intro i _
    rw [mul_assoc, lid_rTensor_tmul_mul]
    congr 3
    ext b
    simp
  rw [Finset.sum_congr rfl h1, ← map_sum, ← map_sum, ← Finset.sum_mul,
    sum_one_tmul_mul_comul_antipode, lid_rTensor_tmul_mul, one_mul]

/-- `evalLeft φ (evalLeft ψ a) = ∑ ψ(a₁) φ(a₂) a₃ = evalLeft (φ ∘ evalLeft ψ) a`. -/
theorem evalLeft_comp_evalLeft (φ ψ : H →ₗ[k] k) :
    evalLeft φ ∘ₗ evalLeft ψ = evalLeft (φ ∘ₗ evalLeft ψ) := by
  ext a
  have h := sum_tmul_tmul_eq (ℛ k a) (fun i => ℛ k ((ℛ k a).left i))
    (fun i => ℛ k ((ℛ k a).right i))
  have h' := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map ψ
    ((TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H)) h
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul] at h'
  rw [LinearMap.comp_apply, evalLeft_eq_sum ψ _ _ _ (ℛ k a).eq, map_sum,
    evalLeft_eq_sum (φ ∘ₗ evalLeft ψ) _ _ _ (ℛ k a).eq]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h'.symm.trans
    (Finset.sum_congr rfl fun i _ => ?_))
  · rw [map_smul, evalLeft_eq_sum φ _ _ _ (ℛ k ((ℛ k a).right i)).eq, Finset.smul_sum]
  · rw [LinearMap.comp_apply, evalLeft_eq_sum ψ _ _ _ (ℛ k ((ℛ k a).left i)).eq, map_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_smul]

/-- `evalLeft φ (x * a) = ∑ x₂ * evalLeft (φ (x₁ ·)) a`. -/
theorem evalLeft_comp_mulLeft (φ : H →ₗ[k] k) (x : H) :
    evalLeft φ ∘ₗ LinearMap.mulLeft k x = ∑ i ∈ (ℛ k x).index,
      LinearMap.mulLeft k ((ℛ k x).right i) ∘ₗ
        evalLeft (φ ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply, evalLeft_apply,
    Bialgebra.comul_mul]
  conv_lhs => rw [← (ℛ k x).eq, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => lid_rTensor_tmul_mul φ _ _ _

/-- `evalLeft φ (S (S a)) = S (S (evalLeft (φ ∘ S ∘ S) a))`. -/
theorem evalLeft_comp_antipode_antipode (φ : H →ₗ[k] k) :
    evalLeft φ ∘ₗ antipode k ∘ₗ antipode k =
      antipode k ∘ₗ antipode k ∘ₗ evalLeft (φ ∘ₗ antipode k ∘ₗ antipode k) := by
  ext a
  have h1 := comul_antipode_eq_sum (R := k) _ _ _ (ℛ k a).eq.symm
  have h2 := comul_antipode_eq_sum (R := k) _ _ _ h1
  simp only [LinearMap.comp_apply]
  rw [evalLeft_eq_sum φ _ _ _ h2.symm, evalLeft_eq_sum _ _ _ _ (ℛ k a).eq]
  simp

/-- Pointwise form of `evalLeft_comp_evalLeft`. -/
theorem evalLeft_evalLeft (φ ψ : H →ₗ[k] k) (a : H) :
    evalLeft φ (evalLeft ψ a) = evalLeft (φ ∘ₗ evalLeft ψ) a :=
  LinearMap.congr_fun (evalLeft_comp_evalLeft φ ψ) a

/-- Pointwise form of `evalLeft_comp_mulLeft`. -/
theorem evalLeft_mul (φ : H →ₗ[k] k) (x a : H) :
    evalLeft φ (x * a) = ∑ i ∈ (ℛ k x).index,
      (ℛ k x).right i * evalLeft (φ ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) a := by
  have h := LinearMap.congr_fun (evalLeft_comp_mulLeft φ x) a
  simpa using h

/-- Pointwise form of `evalLeft_comp_antipode_antipode`. -/
theorem evalLeft_antipode_antipode (φ : H →ₗ[k] k) (a : H) :
    evalLeft φ (antipode k (antipode k a)) =
      antipode k (antipode k (evalLeft (φ ∘ₗ antipode k ∘ₗ antipode k) a)) :=
  LinearMap.congr_fun (evalLeft_comp_antipode_antipode φ) a

/-- `S (S (x * a)) = S (S x) * S (S a)`: the square of the antipode is multiplicative. -/
theorem antipode_antipode_mul (x a : H) :
    antipode k (antipode k (x * a)) = antipode k (antipode k x) * antipode k (antipode k a) := by
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib]

end EvalLeft

section TraceElement

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Module.Free k H]
  [Module.Finite k H]

/-- The functional `X ↦ tr (X ∘ S²)` on the endomorphisms of `H` is invariant under the adjoint
action of `H`: `∑ tr (L_{h₁} ∘ X ∘ L_{S h₂} ∘ S²) = ε h * tr (X ∘ S²)`, where `L_x` is the left
multiplication by `x`. -/
theorem sum_trace_mulLeft_comp_comp_mulLeft (X : H →ₗ[k] H) (h : H) :
    ∑ i ∈ (ℛ k h).index, LinearMap.trace k H (LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ X ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ antipode k ∘ₗ antipode k) =
      counit (R := k) h * LinearMap.trace k H (X ∘ₗ antipode k ∘ₗ antipode k) := by
  have key : ∀ i ∈ (ℛ k h).index,
      LinearMap.trace k H (LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ X ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ antipode k ∘ₗ antipode k) =
      LinearMap.trace k H (X ∘ₗ LinearMap.mulLeft k
        (antipode k (antipode k ((ℛ k h).left i) * (ℛ k h).right i)) ∘ₗ
          antipode k ∘ₗ antipode k) := by
    intro i _
    rw [LinearMap.trace_comp_comm']
    congr 1
    ext a
    simp [antipode_mul_antidistrib]
  rw [Finset.sum_congr rfl key, ← map_sum]
  have h2 : ∑ i ∈ (ℛ k h).index, X ∘ₗ LinearMap.mulLeft k
      (antipode k (antipode k ((ℛ k h).left i) * (ℛ k h).right i)) ∘ₗ
        antipode k ∘ₗ antipode k = counit (R := k) h • (X ∘ₗ antipode k ∘ₗ antipode k) := by
    ext a
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply]
    rw [← map_sum, ← Finset.sum_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit,
      Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, smul_mul_assoc, one_mul, map_smul]
  rw [h2, map_smul, smul_eq_mul]

variable (k H) in
/-- The linear form `φ ↦ tr (evalLeft φ ∘ S²)` on the dual of `H`. -/
noncomputable def traceDualForm : Module.Dual k (Module.Dual k H) :=
  LinearMap.trace k H ∘ₗ LinearMap.lcomp k H (antipode k ∘ₗ antipode k) ∘ₗ evalLeft

variable (k H) in
/-- The *trace element* of a finite free Hopf algebra `H`: the element `Λ` of `H` such that
`φ Λ = tr (a ↦ ∑ φ(S² a₁) S² a₂)` for every linear form `φ` on `H`. In terms of a basis `bᵢ`
with dual basis `bⁱ` it is `∑ᵢ ∑ (S² bᵢ)₁ bⁱ((S² bᵢ)₂)`. -/
noncomputable def traceElement : H :=
  (Module.evalEquiv k H).symm (traceDualForm k H)

/-- The defining property of the trace element: `φ Λ = tr (evalLeft φ ∘ S²)`. -/
theorem apply_traceElement (φ : H →ₗ[k] k) :
    φ (traceElement k H) = LinearMap.trace k H (evalLeft φ ∘ₗ antipode k ∘ₗ antipode k) :=
  Module.apply_evalEquiv_symm_apply k H φ (traceDualForm k H)

/-- Two elements of a finite free module on which all linear forms agree are equal. -/
theorem eq_of_forall_dual_apply_eq {x y : H} (h : ∀ φ : H →ₗ[k] k, φ x = φ y) : x = y := by
  apply (Module.evalEquiv k H).injective
  ext φ
  simpa using h φ

/-- The trace element `Λ` satisfies `S h * Λ = ε h • Λ` for every `h`. -/
theorem antipode_mul_traceElement (h : H) :
    antipode k h * traceElement k H = counit (R := k) h • traceElement k H := by
  refine eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  have h1 : φ (antipode k h * traceElement k H) =
      (φ ∘ₗ LinearMap.mulLeft k (antipode k h)) (traceElement k H) := rfl
  have h2 : (∑ i ∈ (ℛ k h).index, LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ evalLeft φ ∘ₗ
      LinearMap.mulLeft k (antipode k ((ℛ k h).right i))) ∘ₗ antipode k ∘ₗ antipode k =
      ∑ i ∈ (ℛ k h).index, LinearMap.mulLeft k ((ℛ k h).left i) ∘ₗ evalLeft φ ∘ₗ
        LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ antipode k ∘ₗ antipode k := by
    ext a
    simp
  rw [h1, apply_traceElement, ← sum_mulLeft_comp_evalLeft_comp_mulLeft, h2, map_sum,
    sum_trace_mulLeft_comp_comp_mulLeft (evalLeft φ) h, map_smul, apply_traceElement,
    smul_eq_mul]

/-- **The trace element is a left integral.** In a finite free Hopf algebra with surjective
antipode, the trace element `Λ` satisfies `x * Λ = ε x • Λ` for every `x`. -/
theorem mul_traceElement (hS : Function.Surjective (antipode k (A := H))) (x : H) :
    x * traceElement k H = counit (R := k) x • traceElement k H := by
  obtain ⟨h, rfl⟩ := hS x
  rw [antipode_mul_traceElement, counit_antipode]

/-- The counit of the trace element is the trace of the square of the antipode. -/
theorem counit_traceElement :
    counit (R := k) (traceElement k H) = LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  rw [apply_traceElement, evalLeft_counit, LinearMap.id_comp]

end TraceElement

section TraceForm

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- For a basis `bⱼ` of `H` with coordinate forms `bʲ`, and linear forms `g` and elements `l`:
`∑ⱼ ∑ g(a₁ bⱼ) bʲ(S (l a₂)) = ε(a) g(S l)`. -/
theorem sum_coord_comp_evalLeft_mulRight {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (g : H →ₗ[k] k) (l : H) :
    ∑ j, (b.coord j ∘ₗ antipode k ∘ₗ LinearMap.mulLeft k l) ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) =
      g (antipode k l) • (counit : H →ₗ[k] k) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have h1 : ∀ j, b.coord j (antipode k (l * evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) a)) =
      ∑ m ∈ (ℛ k a).index, g ((ℛ k a).left m * (b.coord j
        (antipode k (l * (ℛ k a).right m)) • b j)) := by
    intro j
    rw [evalLeft_eq_sum _ _ _ _ (ℛ k a).eq, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mul_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ m ∈ (ℛ k a).index, ∑ j, g ((ℛ k a).left m * (b.coord j
      (antipode k (l * (ℛ k a).right m)) • b j)) =
      g ((ℛ k a).left m * antipode k ((ℛ k a).right m) * antipode k l) := by
    intro m _
    rw [← map_sum, ← Finset.mul_sum]
    simp only [Module.Basis.coord_apply]
    rw [b.sum_repr, antipode_mul_antidistrib, mul_assoc]
  rw [Finset.sum_congr rfl h2, ← map_sum, ← Finset.sum_mul,
    sum_mul_antipode_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, map_smul, smul_eq_mul, mul_comm]

/-- For a basis `bⱼ` of `H` with coordinate forms `bʲ`, and a linear form `g`:
`∑ⱼ ∑ bʲ(S a₁) g(S² a₂ * bⱼ) = ε(a) g(1)`. -/
theorem sum_mulRight_comp_evalLeft_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (g : H →ₗ[k] k) :
    ∑ j, (g ∘ₗ LinearMap.mulRight k (b j) ∘ₗ antipode k ∘ₗ antipode k) ∘ₗ
        evalLeft (b.coord j ∘ₗ antipode k) =
      g 1 • (counit : H →ₗ[k] k) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have h1 : ∀ j, g (antipode k (antipode k (evalLeft (b.coord j ∘ₗ antipode k) a)) * b j) =
      ∑ m ∈ (ℛ k a).index, g (antipode k (antipode k ((ℛ k a).right m)) *
        (b.coord j (antipode k ((ℛ k a).left m)) • b j)) := by
    intro j
    rw [evalLeft_eq_sum _ _ _ _ (ℛ k a).eq, map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ m ∈ (ℛ k a).index, ∑ j, g (antipode k (antipode k ((ℛ k a).right m)) *
      (b.coord j (antipode k ((ℛ k a).left m)) • b j)) =
      g (antipode k ((ℛ k a).left m * antipode k ((ℛ k a).right m))) := by
    intro m _
    rw [← map_sum, ← Finset.mul_sum]
    simp only [Module.Basis.coord_apply]
    rw [b.sum_repr, antipode_mul_antidistrib]
  rw [Finset.sum_congr rfl h2, ← map_sum, ← map_sum,
    sum_mul_antipode_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one, map_smul,
    antipode_one, map_smul, smul_eq_mul, mul_comm]

/-- The left multiplication by `∑ g(S x₁) x₂`, written with a basis `bⱼ` of `H`:
it is `∑ⱼ evalLeft (bʲ ∘ S) ∘ L_x ∘ evalLeft (g (· bⱼ))`. -/
theorem mulLeft_evalLeft_comp_antipode {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (g : H →ₗ[k] k) (x : H) :
    LinearMap.mulLeft k (evalLeft (g ∘ₗ antipode k) x) =
      ∑ j, evalLeft (b.coord j ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k x ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have h1 : ∀ j, evalLeft (b.coord j ∘ₗ antipode k)
      (x * evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) a) =
      ∑ i ∈ (ℛ k x).index, (ℛ k x).right i *
        evalLeft ((b.coord j ∘ₗ antipode k ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) ∘ₗ
          evalLeft (g ∘ₗ LinearMap.mulRight k (b j))) a := by
    intro j
    rw [evalLeft_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalLeft_evalLeft]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i ∈ (ℛ k x).index, ∑ j, (ℛ k x).right i *
      evalLeft ((b.coord j ∘ₗ antipode k ∘ₗ LinearMap.mulLeft k ((ℛ k x).left i)) ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j))) a =
      (g (antipode k ((ℛ k x).left i)) • (ℛ k x).right i) * a := by
    intro i _
    rw [← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum, sum_coord_comp_evalLeft_mulRight,
      map_smul, evalLeft_counit]
    simp
  rw [Finset.sum_congr rfl h2, evalLeft_eq_sum _ _ _ _ (ℛ k x).eq, Finset.sum_mul]
  rfl

/-- For a basis `bⱼ` of `H` and a linear form `g`:
`∑ⱼ evalLeft (g (· bⱼ)) ∘ S² ∘ evalLeft (bʲ ∘ S) = g(1) S²`. -/
theorem sum_evalLeft_comp_antipode_antipode_comp_evalLeft {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k H) (g : H →ₗ[k] k) :
    ∑ j, evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ antipode k ∘ₗ
        evalLeft (b.coord j ∘ₗ antipode k) =
      g 1 • (antipode k ∘ₗ antipode k : H →ₗ[k] H) := by
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  have h1 : ∀ j, evalLeft (g ∘ₗ LinearMap.mulRight k (b j))
      (antipode k (antipode k (evalLeft (b.coord j ∘ₗ antipode k) a))) =
      antipode k (antipode k
        (evalLeft ((g ∘ₗ LinearMap.mulRight k (b j) ∘ₗ antipode k ∘ₗ antipode k) ∘ₗ
          evalLeft (b.coord j ∘ₗ antipode k)) a)) := by
    intro j
    rw [evalLeft_antipode_antipode, evalLeft_evalLeft]
    rfl
  simp only [h1]
  rw [← map_sum, ← map_sum, ← LinearMap.sum_apply, ← map_sum, sum_mulRight_comp_evalLeft_coord,
    map_smul, evalLeft_counit]
  simp

/-- `φ ((id ⊗ ψ) w) = ψ ((φ ⊗ id) w)` for linear forms `φ`, `ψ` and `w` in `H ⊗ H`. -/
theorem apply_rid_lTensor (φ ψ : H →ₗ[k] k) (w : H ⊗[k] H) :
    φ (TensorProduct.rid k H (ψ.lTensor H w)) = ψ (TensorProduct.lid k H (φ.rTensor H w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp [mul_comm]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (k H) in
/-- The *trace functional* of a finite free Hopf algebra `H`: the linear form `x ↦ tr (L_x ∘ S²)`,
where `L_x` is the left multiplication by `x` and `S` the antipode. -/
noncomputable def traceFunctional : H →ₗ[k] k :=
  LinearMap.trace k H ∘ₗ LinearMap.lcomp k H (antipode k ∘ₗ antipode k) ∘ₗ LinearMap.mul k H

/-- `traceFunctional k H x = tr (L_x ∘ S²)`. -/
theorem traceFunctional_apply (x : H) :
    traceFunctional k H x =
      LinearMap.trace k H (LinearMap.mulLeft k x ∘ₗ antipode k ∘ₗ antipode k) := rfl

/-- The value of the trace functional at `1` is the trace of the square of the antipode. -/
theorem traceFunctional_one :
    traceFunctional k H 1 = LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  rw [traceFunctional_apply, LinearMap.mulLeft_one, LinearMap.id_comp]

variable [Module.Free k H] [Module.Finite k H]

/-- The trace functional `λ` satisfies `∑ g(S x₁) λ(x₂) = g(1) λ(x)` for every linear form `g`. -/
theorem traceFunctional_evalLeft_comp_antipode (g : H →ₗ[k] k) (x : H) :
    traceFunctional k H (evalLeft (g ∘ₗ antipode k) x) = g 1 * traceFunctional k H x := by
  set b := Module.Free.chooseBasis k H
  rw [traceFunctional_apply, mulLeft_evalLeft_comp_antipode b g x]
  have h1 : (∑ j, evalLeft (b.coord j ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k x ∘ₗ
      evalLeft (g ∘ₗ LinearMap.mulRight k (b j))) ∘ₗ antipode k ∘ₗ antipode k =
      ∑ j, evalLeft (b.coord j ∘ₗ antipode k) ∘ₗ (LinearMap.mulLeft k x ∘ₗ
        evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ antipode k) := by
    ext a
    simp
  have h2 : ∑ j, (LinearMap.mulLeft k x ∘ₗ
      evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ antipode k) ∘ₗ
        evalLeft (b.coord j ∘ₗ antipode k) =
      LinearMap.mulLeft k x ∘ₗ (∑ j, evalLeft (g ∘ₗ LinearMap.mulRight k (b j)) ∘ₗ antipode k ∘ₗ
        antipode k ∘ₗ evalLeft (b.coord j ∘ₗ antipode k)) := by
    ext a
    simp
  rw [h1, map_sum, Finset.sum_congr rfl fun j _ => LinearMap.trace_comp_comm' _ _, ← map_sum,
    h2, sum_evalLeft_comp_antipode_antipode_comp_evalLeft, LinearMap.comp_smul, map_smul,
    smul_eq_mul, traceFunctional_apply]

/-- **The trace functional is a left integral on `H`.** In a finite free Hopf algebra with bijective
antipode, the trace functional `λ` satisfies `∑ x₁ λ(x₂) = λ(x) 1` for every `x`. -/
theorem rid_lTensor_traceFunctional_comul (hS : Function.Bijective (antipode k (A := H))) (x : H) :
    TensorProduct.rid k H ((traceFunctional k H).lTensor H (comul x)) =
      traceFunctional k H x • (1 : H) := by
  refine eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  set e : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hS
  have h1 : φ = (φ ∘ₗ e.symm.toLinearMap) ∘ₗ antipode k := by
    ext a
    simp [e]
  have h2 : e.symm 1 = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    simp [e]
  rw [apply_rid_lTensor, ← evalLeft_apply]
  conv_lhs => rw [h1]
  rw [traceFunctional_evalLeft_comp_antipode, map_smul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, h2, smul_eq_mul, mul_comm]

end TraceForm

section Involutive

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- If `S (S x) = x` for all `x`, the square of the antipode is the identity map. -/
theorem antipode_comp_antipode_of_involutive
    (hS : ∀ x : H, antipode k (antipode k x) = x) :
    (antipode k ∘ₗ antipode k : H →ₗ[k] H) = LinearMap.id :=
  LinearMap.ext hS

variable [Module.Free k H] [Module.Finite k H]

/-- If `S (S x) = x` for all `x`, the counit of the trace element is the rank of `H`. -/
theorem counit_traceElement_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x) :
    counit (R := k) (traceElement k H) = (Module.finrank k H : k) := by
  rw [counit_traceElement, antipode_comp_antipode_of_involutive hS, LinearMap.trace_id]

/-- If `S (S x) = x` for all `x`, the trace functional takes the value `rank H` at `1`. -/
theorem traceFunctional_one_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x) :
    traceFunctional k H 1 = (Module.finrank k H : k) := by
  rw [traceFunctional_one, antipode_comp_antipode_of_involutive hS, LinearMap.trace_id]

end Involutive

section Radford

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- In a finite-dimensional Hopf algebra over a field the trace element `Λ` is a left integral:
`x * Λ = ε x • Λ` for every `x`. -/
theorem mul_traceElement_of_field (x : H) :
    x * traceElement k H = counit (R := k) x • traceElement k H :=
  mul_traceElement (antipode_bijective k H).2 x

/-- On a finite-dimensional Hopf algebra over a field the trace functional `λ` is a left
integral: `∑ x₁ λ(x₂) = λ(x) 1` for every `x`. -/
theorem rid_lTensor_traceFunctional_comul_of_field (x : H) :
    TensorProduct.rid k H ((traceFunctional k H).lTensor H (comul x)) =
      traceFunctional k H x • (1 : H) :=
  rid_lTensor_traceFunctional_comul (antipode_bijective k H) x

/-- A finite-dimensional Hopf algebra over a field whose squared antipode has non-zero trace is
a semisimple ring. -/
theorem isSemisimpleRing_of_trace_antipode_sq_ne_zero
    (h : LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0) : IsSemisimpleRing H :=
  isSemisimpleRing_of_integral_of_counit_ne_zero (k := k)
    (mul_traceElement_of_field (k := k) (H := H)) (by rwa [counit_traceElement])

/-- On a finite-dimensional Hopf algebra over a field whose squared antipode has non-zero trace
there is a left integral with value `1` at `1`: the Hopf algebra is cosemisimple. -/
theorem exists_left_integralOn_of_trace_antipode_sq_ne_zero
    (h : LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0) :
    ∃ φ : H →ₗ[k] k,
      (∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • (1 : H)) ∧ φ 1 = 1 := by
  refine ⟨(LinearMap.trace k H (antipode k ∘ₗ antipode k))⁻¹ • traceFunctional k H,
    fun x => ?_, ?_⟩
  · rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
      rid_lTensor_traceFunctional_comul_of_field, LinearMap.smul_apply, smul_eq_mul, mul_smul]
  · rw [LinearMap.smul_apply, traceFunctional_one, smul_eq_mul, inv_mul_cancel₀ h]

end Radford

section InvolutoryField

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- For a left integral `ψ` on `H` and a right integral `ρ` on `H`:
`ψ x * ρ 1 = ρ x * ψ 1`; both sides are `∑ ρ(x₁) ψ(x₂)`. -/
theorem left_integralOn_mul_right_integralOn {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] {ψ ρ : H →ₗ[k] k}
    (hψ : ∀ x : H, TensorProduct.rid k H (ψ.lTensor H (comul x)) = ψ x • (1 : H))
    (hρ : ∀ x : H, TensorProduct.lid k H (ρ.rTensor H (comul x)) = ρ x • (1 : H)) (x : H) :
    ψ x * ρ 1 = ρ x * ψ 1 := by
  have h := apply_rid_lTensor ρ ψ (comul x)
  rwa [hψ, hρ, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h

/-- A finite-dimensional Hopf algebra over a field whose antipode is an involution and whose
dimension is non-zero in the field is a semisimple ring. -/
theorem isSemisimpleRing_of_involutive (hS : ∀ x : H, antipode k (antipode k x) = x)
    (hd : (Module.finrank k H : k) ≠ 0) : IsSemisimpleRing H := by
  apply isSemisimpleRing_of_trace_antipode_sq_ne_zero (k := k)
  rwa [antipode_comp_antipode_of_involutive hS, LinearMap.trace_id]

end InvolutoryField

end Hopf
