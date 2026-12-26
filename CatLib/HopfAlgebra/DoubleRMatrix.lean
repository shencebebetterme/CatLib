/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The canonical R-matrix of the Drinfeld double of a finite-dimensional Hopf algebra is a
universal R-matrix.
-/
public import CatLib.HopfAlgebra.DrinfeldDoubleHopfAlgebra
public import CatLib.HopfAlgebra.Quasitriangular

@[expose] public section
/-! # The Drinfeld double is quasitriangular -/

open TensorProduct Coalgebra HopfAlgebra

noncomputable section

namespace Hopf

section Outer

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- `p ⊗ (r ⊗ z) ↦ (p ⊗ z) ⊗ r`. -/
private def outerSwap : H ⊗[k] (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) ⊗[k] H :=
  (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k H H).toLinearMap.lTensor H

private theorem comulOuter_eq (a : H) :
    comulOuter k H a = outerSwap (comul.lTensor H (comul a)) :=
  rfl

/-- `p ⊗ (r ⊗ (z ⊗ c)) ↦ p ⊗ (r ⊗ z * S c)`. -/
private def mulAntipode₄ : H ⊗[k] (H ⊗[k] (H ⊗[k] H)) →ₗ[k] H ⊗[k] (H ⊗[k] H) :=
  ((LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H).lTensor H

private theorem outerSwap_mul_antipode (X : H ⊗[k] (H ⊗[k] H)) (c : H) :
    outerSwap X * ((1 ⊗ₜ[k] antipode k c) ⊗ₜ[k] 1) =
      outerSwap (mulAntipode₄ ((TensorProduct.assoc k H H H).toLinearMap.lTensor H
        (TensorProduct.assoc k H (H ⊗[k] H) H (X ⊗ₜ[k] c)))) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, add_mul, add_tmul, hX, hY]
  | tmul p Y =>
    induction Y using TensorProduct.inductionOn with
    | add X Y hX hY => simp only [tmul_add, map_add, add_mul, add_tmul, hX, hY]
    | tmul r z => simp [outerSwap, mulAntipode₄]

private theorem mulAntipode₄_comul (h : H) :
    mulAntipode₄ ((TensorProduct.assoc k H H H).toLinearMap.lTensor H
        (TensorProduct.assoc k H (H ⊗[k] H) H
          ((comul.lTensor H ∘ₗ comul).rTensor H (comul (R := k) h)))) =
      ((TensorProduct.mk k H H).flip 1).lTensor H (comul h) := by
  have h1 : (TensorProduct.assoc k H H H).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc k H (H ⊗[k] H) H).toLinearMap ∘ₗ
        (comul.lTensor H ∘ₗ comul).rTensor H ∘ₗ comul =
      (comul.lTensor H).lTensor H ∘ₗ comul.lTensor H ∘ₗ comul (R := k) (A := H) := by
    simp only [coassoc_simps]
  have h2 : mulAntipode₄ ∘ₗ (comul.lTensor H).lTensor H ∘ₗ comul.lTensor H ∘ₗ
        comul (R := k) (A := H) =
      ((TensorProduct.mk k H H).flip 1).lTensor H ∘ₗ comul := by
    unfold mulAntipode₄
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
      LinearMap.comp_assoc, mul_antipode_lTensor_comul, ← LinearMap.comp_assoc,
      ← LinearMap.lTensor_comp]
    have h3 : (Algebra.linearMap k H ∘ₗ counit).lTensor H ∘ₗ comul =
        (TensorProduct.mk k H H).flip 1 := by
      ext x
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        lTensor_counit_comul, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
      rfl
    rw [h3]
  have := congr($h1 h)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [this]
  exact congr($h2 h)

/-- `∑ (h₁ ⊗ h₃ * S h₄) ⊗ h₂ = ∑ (h₁ ⊗ 1) ⊗ h₂`, for a decomposition `∑ aⱼ ⊗ cⱼ` of the coproduct
of `h`. -/
theorem sum_comulOuter_mul_antipode {h : H} {κ : Type*} (s : Finset κ) (a c : κ → H)
    (hs : ∑ j ∈ s, a j ⊗ₜ[k] c j = comul h) :
    ∑ j ∈ s, comulOuter k H (a j) * ((1 ⊗ₜ[k] antipode k (c j)) ⊗ₜ[k] 1) =
      ∑ j ∈ s, (a j ⊗ₜ[k] 1) ⊗ₜ[k] c j := by
  have h1 : ∀ j, comulOuter k H (a j) * ((1 ⊗ₜ[k] antipode k (c j)) ⊗ₜ[k] 1) =
      (outerSwap ∘ₗ mulAntipode₄ ∘ₗ (TensorProduct.assoc k H H H).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc k H (H ⊗[k] H) H).toLinearMap ∘ₗ
        (comul.lTensor H ∘ₗ comul).rTensor H) (a j ⊗ₜ[k] c j) := fun j => by
    rw [comulOuter_eq, outerSwap_mul_antipode]
    rfl
  simp only [h1]
  rw [← map_sum, hs]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [mulAntipode₄_comul, ← hs]
  simp [outerSwap]

end Outer

section Canonical

variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
variable {N : Type*} [AddCommMonoid N] [Module k N]

/-- The coordinate forms of a basis of `H`, as elements of the dual. -/
private def coordForm (i : ι) : Dual k H :=
  (Dual.linearEquiv k H).symm (b.coord i)

omit [Fintype ι] in
private theorem coordForm_apply (i : ι) (x : H) : coordForm b i x = b.repr x i :=
  rfl

/-- `∑ eⁱ(x) φ(eᵢ) = φ(x)`. -/
private theorem sum_coordForm_smul (φ : H →ₗ[k] N) (x : H) :
    ∑ i, coordForm b i x • φ (b i) = φ x := by
  conv_rhs => rw [← b.sum_repr x, map_sum]
  simp [coordForm_apply]

/-- `∑ f(eᵢ) eⁱ = f`. -/
private theorem sum_apply_smul_coordForm (f : Dual k H) : ∑ i, f (b i) • coordForm b i = f := by
  ext x
  rw [Dual.finsetSum_apply]
  conv_rhs => rw [← b.sum_repr x, map_sum]
  simp [coordForm_apply, mul_comm]

variable (k H N) in
/-- Pairing the last leg, a linear form, with `x`: `n ⊗ f ↦ f x • n`. -/
private def evalRight (x : H) : N ⊗[k] Dual k H →ₗ[k] N :=
  (TensorProduct.rid k N).toLinearMap ∘ₗ
    (LinearMap.applyₗ x ∘ₗ (Dual.linearEquiv k H).toLinearMap).lTensor N

private theorem evalRight_tmul (x : H) (n : N) (f : Dual k H) :
    evalRight k H N x (n ⊗ₜ[k] f) = f x • n := by
  simp [evalRight]

private theorem sum_evalRight_tmul (t : N ⊗[k] Dual k H) :
    ∑ i, evalRight k H N (b i) t ⊗ₜ[k] coordForm b i = t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, add_tmul, Finset.sum_add_distrib, hs, ht]
  | tmul n f => simp only [evalRight_tmul, smul_tmul, ← tmul_sum, sum_apply_smul_coordForm]

include b in
private theorem evalRight_ext {s t : N ⊗[k] Dual k H}
    (h : ∀ x, evalRight k H N x s = evalRight k H N x t) : s = t := by
  rw [← sum_evalRight_tmul b s, ← sum_evalRight_tmul b t]
  simp only [h]

private theorem evalRight_sum_tmul_coordForm (φ : H →ₗ[k] N) (x : H) :
    evalRight k H N x (∑ i, φ (b i) ⊗ₜ[k] coordForm b i) = φ x := by
  simp only [map_sum, evalRight_tmul, sum_coordForm_smul]

/-- Sliding a linear map through the canonical element. -/
private theorem sum_comp_tmul_coordForm (φ : H →ₗ[k] N) (ψ : H →ₗ[k] H) (g : ι → Dual k H)
    (hg : ∀ i x, g i x = coordForm b i (ψ x)) :
    ∑ i, φ (ψ (b i)) ⊗ₜ[k] coordForm b i = ∑ i, φ (b i) ⊗ₜ[k] g i := by
  refine evalRight_ext b fun x => ?_
  have h1 := evalRight_sum_tmul_coordForm b (φ ∘ₗ ψ) x
  simp only [LinearMap.comp_apply] at h1
  rw [h1]
  simp only [map_sum, evalRight_tmul, hg, sum_coordForm_smul]

private theorem sum_dualDistrib_smul (z : H ⊗[k] H) :
    ∑ i, ∑ j, Dual.dualDistrib k H (coordForm b i ⊗ₜ[k] coordForm b j) z • (b i ⊗ₜ[k] b j) =
      z := by
  induction z using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, add_smul, Finset.sum_add_distrib, hs, ht]
  | tmul u v =>
    have hu := sum_coordForm_smul b (LinearMap.id (R := k) (M := H)) u
    have hv := sum_coordForm_smul b (LinearMap.id (R := k) (M := H)) v
    simp only [LinearMap.id_apply] at hu hv
    conv_rhs => rw [← hu, ← hv]
    simp only [Dual.dualDistrib_tmul, sum_tmul, tmul_sum, smul_tmul_smul]
    exact Finset.sum_comm

end Canonical

section Coalgebra

variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
variable {N : Type*} [AddCommMonoid N] [Module k N]

/-- The canonical element `∑ eᵢ ⊗ eⁱ` turns the coproduct of `H` into the product of forms:
`∑ Φ (eᵢ ⊗ eⱼ) ⊗ eⁱ * eʲ = ∑ Φ (Δ eᵢ) ⊗ eⁱ`. -/
private theorem sum_sum_tmul_coordForm_mul (Φ : H ⊗[k] H →ₗ[k] N) :
    ∑ i, ∑ j, Φ (b i ⊗ₜ[k] b j) ⊗ₜ[k] (coordForm b i * coordForm b j) =
      ∑ i, Φ (comul (b i)) ⊗ₜ[k] coordForm b i := by
  refine evalRight_ext b fun x => ?_
  have h1 := evalRight_sum_tmul_coordForm b (Φ ∘ₗ comul) x
  simp only [LinearMap.comp_apply] at h1
  rw [h1]
  conv_rhs => rw [← sum_dualDistrib_smul b (comul x)]
  simp only [map_sum, evalRight_tmul, Dual.mul_apply_eq_dualDistrib, map_smul]

end Coalgebra

section Algebra

variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H]
  [Module.Free k H] [Module.Finite k H]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)

/-- `Δ f = ∑ f (· * eᵢ) ⊗ eⁱ`, read through the evaluation of the last leg. -/
private theorem evalRight_comul (f : Dual k H) (z y : H) :
    evalRight k H (Dual k H) z (Dual.comul k H f) y = f (y * z) := by
  rw [← Dual.dualDistrib_comul_tmul]
  generalize Dual.comul k H f = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, Dual.add_apply, LinearMap.add_apply, hs, ht]
  | tmul g₁ g₂ => simp [evalRight_tmul, mul_comm]

/-- `Δᵒᵖ f = ∑ f (eᵢ * ·) ⊗ eⁱ`, read through the evaluation of the last leg. -/
private theorem evalRight_comm_comul (f : Dual k H) (z y : H) :
    evalRight k H (Dual k H) z (TensorProduct.comm k _ _ (Dual.comul k H f)) y = f (z * y) := by
  rw [← Dual.dualDistrib_comul_tmul]
  generalize Dual.comul k H f = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, Dual.add_apply, LinearMap.add_apply, hs, ht]
  | tmul g₁ g₂ => simp [evalRight_tmul]

/-- The canonical element `∑ eᵢ ⊗ eⁱ` turns the coproduct of forms into the product of `H`:
`∑ eᵢ ⊗ Δ eⁱ = ∑ eᵢ * eⱼ ⊗ (eⁱ ⊗ eʲ)`. -/
private theorem sum_tmul_comul_coordForm :
    ∑ i, b i ⊗ₜ[k] Dual.comul k H (coordForm b i) =
      ∑ i, ∑ j, (b i * b j) ⊗ₜ[k] (coordForm b i ⊗ₜ[k] coordForm b j) := by
  have h1 : ∀ f : Dual k H, Dual.comul k H f =
      ∑ p, ∑ q, f (b p * b q) • (coordForm b p ⊗ₜ[k] coordForm b q) := fun f => by
    rw [Dual.comul_eq_iff]
    intro x y
    have hx := sum_coordForm_smul b (LinearMap.id (R := k) (M := H)) x
    have hy := sum_coordForm_smul b (LinearMap.id (R := k) (M := H)) y
    simp only [LinearMap.id_apply] at hx hy
    conv_rhs => rw [← hx, ← hy]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      Dual.dualDistrib_tmul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  simp only [h1, tmul_sum, tmul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 := sum_coordForm_smul b
    ((TensorProduct.mk k H (Dual k H ⊗[k] Dual k H)).flip (coordForm b p ⊗ₜ[k] coordForm b q))
    (b p * b q)
  simpa [smul_tmul'] using h2

end Algebra

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The linear forms are a subalgebra of the Drinfeld double. -/
theorem inl_mul_inl (f g : Dual k H) : inl k H f * inl k H g = inl k H (f * g) := by
  rw [mul_def, mul_eq_doubleMul]
  exact doubleMul_tmul_one_tmul _ _ f g 1

/-- `H` is a subalgebra of the Drinfeld double. -/
theorem inr_mul_inr (h x : H) : inr k H h * inr k H x = inr k H (h * x) := by
  rw [mul_def, mul_eq_doubleMul]
  exact doubleMul_tmul_one_tmul' _ _ 1 h x

/-- In the Drinfeld double, `f ⊗ h` is the product of `f ⊗ 1` and `1 ⊗ h`. -/
theorem inl_mul_inr (f : Dual k H) (h : H) :
    inl k H f * inr k H h = (f ⊗ₜ[k] h : Dual k H ⊗[k] H) := by
  rw [mul_def, mul_eq_doubleMul]
  have := doubleMul_tmul_one_tmul' (antipodeInv_antipode k H) (antipode_antipodeInv k H) f 1 h
  rwa [one_mul] at this

theorem inr_one : inr k H 1 = 1 :=
  rfl

theorem inl_one : inl k H 1 = 1 :=
  rfl

/-- In the Drinfeld double, `(1 ⊗ a) (g ⊗ 1)` is the action of `∑ (a₁ ⊗ a₃) ⊗ a₂` on `g ⊗ 1`. -/
theorem inr_mul_inl (a : H) (g : Dual k H) :
    inr k H a * inl k H g =
      tripleAct k (antipodeInv_antipode k H) (antipode_antipodeInv k H) (comulOuter k H a)
        (g ⊗ₜ[k] 1) := by
  rw [mul_def, mul_eq_doubleMul]
  exact congr($(doubleMul_one_tmul (antipodeInv_antipode k H) (antipode_antipodeInv k H) a)
    (g ⊗ₜ[k] (1 : H)))

/-- The symmetric form of the commutation relation of the Drinfeld double:
`∑ h₁ * f (h₂ * ·) = ∑ f (· * h₁) * h₂`, for a decomposition `∑ aⱼ ⊗ cⱼ` of the coproduct
of `h`. -/
theorem sum_inr_mul_inl_translate (f : Dual k H) {h : H} {κ : Type*} (s : Finset κ)
    (a c : κ → H) (hs : ∑ j ∈ s, a j ⊗ₜ[k] c j = Coalgebra.comul h) :
    ∑ j ∈ s, inr k H (a j) * inl k H (Hopf.translate k (c j) 1 f) =
      ∑ j ∈ s, inl k H (Hopf.translate k 1 (a j) f) * inr k H (c j) := by
  have hT := antipodeInv_antipode k H
  have hT' := antipode_antipodeInv k H
  let F : (H ⊗[k] H) ⊗[k] H →ₗ[k] DrinfeldDouble k H :=
    LinearMap.applyₗ (f ⊗ₜ[k] (1 : H)) ∘ₗ (tripleAct k hT hT').toLinearMap
  have hF : ∀ m, F m = tripleAct k hT hT' m (f ⊗ₜ[k] 1) := fun m => rfl
  have h1 : ∀ j, inr k H (a j) * inl k H (Hopf.translate k (c j) 1 f) =
      F (comulOuter k H (a j) * ((1 ⊗ₜ[k] HopfAlgebra.antipode k (c j)) ⊗ₜ[k] 1)) := fun j => by
    have h2 : Hopf.translate k (c j) 1 f =
        biTranslate k hT hT' (1 ⊗ₜ[k] HopfAlgebra.antipode k (c j)) f := by
      ext y
      simp [hT]
    rw [inr_mul_inl, h2, hF, map_mul, Module.End.mul_apply, tripleAct_tmul_apply, mul_one]
  have h3 : ∀ j, inl k H (Hopf.translate k 1 (a j) f) * inr k H (c j) =
      F ((a j ⊗ₜ[k] 1) ⊗ₜ[k] c j) := fun j => by
    rw [inl_mul_inr, hF, tripleAct_tmul_apply, mul_one, biTranslate_tmul, antipodeInv_one hT]
  simp only [h1, h3]
  rw [← map_sum, ← map_sum, sum_comulOuter_mul_antipode s a c hs]

/-- The coproduct of the Drinfeld double on `H`: `Δ (1 ⊗ h) = ∑ (1 ⊗ h₁) ⊗ (1 ⊗ h₂)`. -/
theorem comul_inr (h : H) :
    comul k H (inr k H h) = TensorProduct.map (inr k H) (inr k H) (Coalgebra.comul h) := by
  have h1 : ∀ z : H ⊗[k] H,
      (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H)
        (((1 : Dual k H) ⊗ₜ[k] (1 : Dual k H)) ⊗ₜ[k] z) =
      TensorProduct.map (inr k H) (inr k H) z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add s t hs ht =>
      simp only [tmul_add, map_add, hs, ht]
      rfl
    | tmul u v => rfl
  change (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H)
      ((TensorProduct.comm k _ _ (Dual.comul k H 1)) ⊗ₜ[k] Coalgebra.comul h) = _
  rw [Dual.comul_one, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul, h1]

/-- The coproduct of the Drinfeld double on the linear forms:
`Δ (f ⊗ 1) = ∑ (f₂ ⊗ 1) ⊗ (f₁ ⊗ 1)`. -/
theorem comul_inl (f : Dual k H) :
    comul k H (inl k H f) =
      TensorProduct.map (inl k H) (inl k H) (TensorProduct.comm k _ _ (Dual.comul k H f)) := by
  have h1 : ∀ t : Dual k H ⊗[k] Dual k H,
      (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H)
        (t ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H))) =
      TensorProduct.map (inl k H) (inl k H) t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht =>
      simp only [add_tmul, map_add, hs, ht]
      rfl
    | tmul u v => rfl
  change (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H)
      ((TensorProduct.comm k _ _ (Dual.comul k H f)) ⊗ₜ[k] Coalgebra.comul (1 : H)) = _
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, h1]

/-- The canonical R-matrix of the Drinfeld double in a basis `eᵢ` of `H` with coordinate forms
`eⁱ`: `R = ∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)`. -/
theorem rMatrix_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    rMatrix k H =
      ∑ i, inr k H (b i) ⊗ₜ[k] inl k H ((Dual.linearEquiv k H).symm (b.coord i)) := by
  have hC : (dualTensorHomEquiv k H H).symm LinearMap.id = ∑ i, b.coord i ⊗ₜ[k] b i := by
    rw [LinearEquiv.symm_apply_eq]
    ext x
    simp [b.sum_repr]
  unfold rMatrix
  rw [hC]
  simp [map_sum]

private theorem rMatrix_eq_sum_coordForm {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    rMatrix k H = ∑ i, inr k H (b i) ⊗ₜ[k] inl k H (coordForm b i) :=
  rMatrix_eq_sum k H b

omit [FiniteDimensional k H] in
private theorem sum_sum_tmul_inl_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    {N : Type*} [AddCommGroup N] [Module k N] (Φ : H ⊗[k] H →ₗ[k] N) :
    ∑ i, ∑ j, Φ (b i ⊗ₜ[k] b j) ⊗ₜ[k] inl k H (coordForm b i * coordForm b j) =
      ∑ i, Φ (Coalgebra.comul (b i)) ⊗ₜ[k] inl k H (coordForm b i) := by
  simpa [map_sum] using congrArg ((inl k H).lTensor N) (sum_sum_tmul_coordForm_mul b Φ)

/-- The first hexagon identity of the canonical R-matrix of the Drinfeld double:
`(Δ ⊗ id) R = R₁₃ R₂₃`. -/
theorem rTensor_comul_rMatrix :
    (comul k H).rTensor (DrinfeldDouble k H) (rMatrix k H) =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft :
            DrinfeldDouble k H →ₐ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H)
          (AlgHom.id k (DrinfeldDouble k H)) (rMatrix k H) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight :
            DrinfeldDouble k H →ₐ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H)
          (AlgHom.id k (DrinfeldDouble k H)) (rMatrix k H) := by
  have b := Module.finBasis k H
  rw [rMatrix_eq_sum_coordForm k H b]
  simp only [map_sum, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.coe_id, id_eq, comul_inr]
  rw [Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, inl_mul_inl]
  exact (sum_sum_tmul_inl_mul k H b (TensorProduct.map (inr k H) (inr k H))).symm

/-- The second hexagon identity of the canonical R-matrix of the Drinfeld double:
`(id ⊗ Δ) R = R₁₃ R₁₂`. -/
theorem assoc_symm_lTensor_comul_rMatrix :
    (TensorProduct.assoc k (DrinfeldDouble k H) (DrinfeldDouble k H) (DrinfeldDouble k H)).symm
        ((comul k H).lTensor (DrinfeldDouble k H) (rMatrix k H)) =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft :
            DrinfeldDouble k H →ₐ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H)
          (AlgHom.id k (DrinfeldDouble k H)) (rMatrix k H) *
        (Algebra.TensorProduct.includeLeft :
          DrinfeldDouble k H ⊗[k] DrinfeldDouble k H →ₐ[k]
            (DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) ⊗[k] DrinfeldDouble k H)
          (rMatrix k H) := by
  have b := Module.finBasis k H
  rw [rMatrix_eq_sum_coordForm k H b]
  simp only [map_sum, LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_id, id_eq, comul_inl]
  rw [Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, inr_mul_inr]
  have key := congrArg
    ((TensorProduct.assoc k (DrinfeldDouble k H) (DrinfeldDouble k H)
        (DrinfeldDouble k H)).symm.toLinearMap ∘ₗ
      TensorProduct.map (inr k H) (TensorProduct.map (inl k H) (inl k H) ∘ₗ
        (TensorProduct.comm k (Dual k H) (Dual k H)).toLinearMap))
    (sum_tmul_comul_coordForm b)
  simpa [map_sum] using key

/-- The canonical R-matrix of the Drinfeld double is invertible, with inverse
`∑ (1 ⊗ S eᵢ) ⊗ (eⁱ ⊗ 1)`. -/
theorem isUnit_rMatrix : IsUnit (rMatrix k H) := by
  have b := Module.finBasis k H
  have hone : ∑ i, (Coalgebra.counit (R := k) (b i) • (1 : DrinfeldDouble k H)) ⊗ₜ[k]
      inl k H (coordForm b i) = 1 := by
    have h1 := sum_apply_smul_coordForm b (1 : Dual k H)
    simp only [Dual.one_apply] at h1
    simp only [smul_tmul, ← map_smul, ← tmul_sum, ← map_sum, h1]
    rfl
  have hl : rMatrix k H *
      ∑ i, inr k H (HopfAlgebra.antipode k (b i)) ⊗ₜ[k] inl k H (coordForm b i) = 1 := by
    rw [rMatrix_eq_sum_coordForm k H b, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, inr_mul_inr, inl_mul_inl]
    have h2 := sum_sum_tmul_inl_mul k H b
      (inr k H ∘ₗ LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H)
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, inr_one] at h2
    rw [h2, hone]
  have hr : (∑ i, inr k H (HopfAlgebra.antipode k (b i)) ⊗ₜ[k] inl k H (coordForm b i)) *
      rMatrix k H = 1 := by
    rw [rMatrix_eq_sum_coordForm k H b, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, inr_mul_inr, inl_mul_inl]
    have h2 := sum_sum_tmul_inl_mul k H b
      (inr k H ∘ₗ LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H)
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, inr_one] at h2
    rw [h2, hone]
  exact ⟨⟨_, _, hl, hr⟩, rfl⟩

/-- The canonical R-matrix intertwines the coproduct and the opposite coproduct of the Drinfeld
double on `H`: `R Δ(1 ⊗ h) = Δᵒᵖ(1 ⊗ h) R`. -/
theorem rMatrix_mul_comul_inr (h : H) :
    rMatrix k H * comul k H (inr k H h) =
      TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) (comul k H (inr k H h)) *
        rMatrix k H := by
  have b := Module.finBasis k H
  rw [comul_inr, ← (ℛ k h).eq]
  simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul]
  rw [rMatrix_eq_sum_coordForm k H b, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, inr_mul_inr]
  have hL : ∀ a c : H, ∑ i, inr k H (b i * a) ⊗ₜ[k] (inl k H (coordForm b i) * inr k H c) =
      ∑ i, inr k H (b i) ⊗ₜ[k]
        (inl k H (Hopf.translate k 1 a (coordForm b i)) * inr k H c) := by
    intro a c
    have h1 := sum_comp_tmul_coordForm b (inr k H) (LinearMap.mulRight k a)
      (fun i => Hopf.translate k 1 a (coordForm b i)) (fun i x => by simp)
    have h2 := congrArg
      ((LinearMap.mulRight k (inr k H c) ∘ₗ inl k H).lTensor (DrinfeldDouble k H)) h1
    simpa [map_sum] using h2
  have hR : ∀ a c : H, ∑ i, inr k H (c * b i) ⊗ₜ[k] (inr k H a * inl k H (coordForm b i)) =
      ∑ i, inr k H (b i) ⊗ₜ[k]
        (inr k H a * inl k H (Hopf.translate k c 1 (coordForm b i))) := by
    intro a c
    have h1 := sum_comp_tmul_coordForm b (inr k H) (LinearMap.mulLeft k c)
      (fun i => Hopf.translate k c 1 (coordForm b i)) (fun i x => by simp)
    have h2 := congrArg
      ((LinearMap.mulLeft k (inr k H a) ∘ₗ inl k H).lTensor (DrinfeldDouble k H)) h1
    simpa [map_sum] using h2
  rw [Finset.sum_comm]
  simp only [hL, hR]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inr_mul_inl_translate k H (coordForm b i) _ _ _ (ℛ k h).eq]

omit [FiniteDimensional k H] in
/-- `v ↦ f (v * ·)`, as a linear map from `H` to its linear forms. -/
private def leftTr (f : Dual k H) : H →ₗ[k] Dual k H where
  toFun v := Hopf.translate k v 1 f
  map_add' u v := by
    ext y
    simp [add_mul]
  map_smul' c v := by
    ext y
    simp

omit [FiniteDimensional k H] in
/-- `u ↦ f (· * u)`, as a linear map from `H` to its linear forms. -/
private def rightTr (f : Dual k H) : H →ₗ[k] Dual k H where
  toFun u := Hopf.translate k 1 u f
  map_add' u v := by
    ext y
    simp [mul_add]
  map_smul' c v := by
    ext y
    simp

/-- The canonical R-matrix intertwines the coproduct and the opposite coproduct of the Drinfeld
double on the linear forms: `R Δ(f ⊗ 1) = Δᵒᵖ(f ⊗ 1) R`. -/
theorem rMatrix_mul_comul_inl (f : Dual k H) :
    rMatrix k H * comul k H (inl k H f) =
      TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) (comul k H (inl k H f)) *
        rMatrix k H := by
  have b := Module.finBasis k H
  have hL : TensorProduct.comm k _ _ (Dual.comul k H f) =
      ∑ p, leftTr k H f (b p) ⊗ₜ[k] coordForm b p := by
    rw [← sum_evalRight_tmul b (TensorProduct.comm k _ _ (Dual.comul k H f))]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    ext y
    rw [evalRight_comm_comul]
    simp [leftTr]
  have hR : Dual.comul k H f = ∑ q, rightTr k H f (b q) ⊗ₜ[k] coordForm b q := by
    rw [← sum_evalRight_tmul b (Dual.comul k H f)]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ext y
    rw [evalRight_comul]
    simp [rightTr]
  have hcomm : ∀ t : Dual k H ⊗[k] Dual k H,
      TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H)
        (TensorProduct.map (inl k H) (inl k H) (TensorProduct.comm k _ _ t)) =
      TensorProduct.map (inl k H) (inl k H) t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul u v => simp
  have h1 : comul k H (inl k H f) =
      ∑ p, inl k H (leftTr k H f (b p)) ⊗ₜ[k] inl k H (coordForm b p) := by
    rw [comul_inl, hL]
    simp [map_sum]
  have h2 : TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H)
      (comul k H (inl k H f)) =
      ∑ q, inl k H (rightTr k H f (b q)) ⊗ₜ[k] inl k H (coordForm b q) := by
    rw [comul_inl, hcomm, hR]
    simp [map_sum]
  rw [h2, h1, rMatrix_eq_sum_coordForm k H b, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, inl_mul_inl]
  have e1 := sum_sum_tmul_inl_mul k H b (TensorProduct.lift
    ((LinearMap.mul k (DrinfeldDouble k H)).compl₁₂ (inr k H) (inl k H ∘ₗ leftTr k H f)))
  have e2 := sum_sum_tmul_inl_mul k H b (TensorProduct.lift
    ((LinearMap.mul k (DrinfeldDouble k H)).compl₁₂ (inl k H ∘ₗ rightTr k H f) (inr k H)))
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply] at e1 e2
  rw [e1, e2]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← (ℛ k (b i)).eq]
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply]
  exact sum_inr_mul_inl_translate k H f _ _ _ (ℛ k (b i)).eq

/-- The canonical R-matrix intertwines the coproduct and the opposite coproduct of the Drinfeld
double: `R Δ(x) = Δᵒᵖ(x) R`. -/
theorem rMatrix_mul_comul (x : DrinfeldDouble k H) :
    rMatrix k H * comul k H x =
      TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) (comul k H x) *
        rMatrix k H := by
  have h3 : ∀ u v : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H,
      TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) (u * v) =
        TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) u *
          TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H) v :=
    map_mul (Algebra.TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H))
  have key : LinearMap.mulLeft k (rMatrix k H) ∘ₗ comul k H =
      LinearMap.mulRight k (rMatrix k H) ∘ₗ
        (TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H)).toLinearMap ∘ₗ
        comul k H := by
    refine TensorProduct.ext' fun f h => ?_
    change rMatrix k H * comul k H (f ⊗ₜ[k] h : Dual k H ⊗[k] H) =
      TensorProduct.comm k (DrinfeldDouble k H) (DrinfeldDouble k H)
        (comul k H (f ⊗ₜ[k] h : Dual k H ⊗[k] H)) * rMatrix k H
    rw [← inl_mul_inr, comul_mul, ← mul_assoc, rMatrix_mul_comul_inl, mul_assoc,
      rMatrix_mul_comul_inr, ← mul_assoc, h3]
  exact congr($key x)

/-- The Drinfeld double of a finite-dimensional Hopf algebra is quasitriangular: its canonical
R-matrix `∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` is a universal R-matrix. -/
theorem isUniversalRMatrix_rMatrix : IsUniversalRMatrix k (rMatrix k H) where
  isUnit := isUnit_rMatrix k H
  mul_comul := rMatrix_mul_comul k H
  comul_fst := rTensor_comul_rMatrix k H
  comul_snd := assoc_symm_lTensor_comul_rMatrix k H

/-- The antipode of the Drinfeld double restricts to the antipode of `H`:
`S (1 ⊗ h) = 1 ⊗ S h`. -/
theorem antipode_inr (h : H) :
    antipode k H (inr k H h) = inr k H (HopfAlgebra.antipode k h) := by
  have h1 : dualPrecomp k (antipodeInv k H) (1 : Dual k H) = 1 := by
    ext y
    simp [counit_antipodeInv (antipode_antipodeInv k H)]
  change inr k H (HopfAlgebra.antipode k h) * inl k H (dualPrecomp k (antipodeInv k H) 1) = _
  rw [h1, inl_one, mul_one]

/-- The antipode of the Drinfeld double on the linear forms: `S (f ⊗ 1) = f ∘ S⁻¹ ⊗ 1`. -/
theorem antipode_inl (f : Dual k H) :
    antipode k H (inl k H f) = inl k H (dualPrecomp k (antipodeInv k H) f) := by
  change inr k H (HopfAlgebra.antipode k 1) * inl k H (dualPrecomp k (antipodeInv k H) f) = _
  rw [antipode_one, inr_one, one_mul]

end DrinfeldDouble

end Hopf
