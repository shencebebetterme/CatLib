/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:45:04 +08:00
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Recovering two tensor factors from a pair of Hopf projections

The convolution quotient of the projections controls surjectivity of
their tensor product after the coproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H D : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [Semiring D] [Bialgebra k D] (p q : D →ₐc[k] H)
local notation "B" => H ⊗[k] H
local notation "l" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "r" => (Algebra.TensorProduct.includeRight : H →ₐ[k] B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "S" => antipode k (A := H)
local notation "P" => toConv p.toCoalgHom.toLinearMap
local notation "Q" => toConv q.toCoalgHom.toLinearMap
local notation "N" => toConv ((S) ∘ₗ p.toCoalgHom.toLinearMap)

def paired : D →ₐ[k] B :=
  (Algebra.TensorProduct.map p.toAlgHom q.toAlgHom).comp (Bialgebra.comulAlgHom k D)

def quotientMap : D →ₗ[k] H := ((N) * (Q)).ofConv

theorem paired_apply (x : D) :
    paired p q x = TensorProduct.map p.toCoalgHom.toLinearMap q.toCoalgHom.toLinearMap
      (comul (R := k) x) := rfl

theorem paired_conv :
    toConv (paired p q).toLinearMap = (l).convPostcomp (P) * (r).convPostcomp (Q) := by
  apply WithConv.ext
  change TensorProduct.map p.toCoalgHom.toLinearMap q.toCoalgHom.toLinearMap ∘ₗ comul =
    LinearMap.mul' k _ ∘ₗ TensorProduct.map ((l).toLinearMap ∘ₗ p.toCoalgHom.toLinearMap)
      ((r).toLinearMap ∘ₗ q.toCoalgHom.toLinearMap) ∘ₗ comul
  rw [← LinearMap.comp_assoc]
  congr 1
  ext a b
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem paired_same (x : D) : paired p p x = comul (R := k) (p x) :=
  CoalgHomClass.map_comp_comul_apply p x

theorem paired_factor :
    toConv (paired p q).toLinearMap =
      (δ₀).convPostcomp (P) * (r).convPostcomp (toConv (quotientMap p q)) := by
  have ep : P * N = 1 :=
    (map_mul p.toCoalgHom.convPrecomp (toConv LinearMap.id) (toConv (S))).symm.trans
      (by rw [LinearMap.id_mul_antipode, map_one])
  have d : (δ₀).convPostcomp (P) = toConv (paired p p).toLinearMap :=
    WithConv.ext (LinearMap.ext fun x => (paired_same p x).symm)
  rw [d, paired_conv, paired_conv, mul_assoc, ← map_mul]
  change _ = _ * (r).convPostcomp (P * (N * Q))
  rw [← mul_assoc (P), ep, one_mul]

theorem paired_cancel :
    (δ₀).convPostcomp (N) * toConv (paired p q).toLinearMap =
      (r).convPostcomp (toConv (quotientMap p q)) := by
  have ep : N * P = 1 :=
    (map_mul p.toCoalgHom.convPrecomp (toConv (S)) (toConv LinearMap.id)).symm.trans
      (by rw [LinearMap.antipode_mul_id, map_one])
  rw [paired_factor, ← mul_assoc, ← map_mul, ep, map_one, one_mul]

theorem paired_diagonal (i : H →ₐc[k] D) (hp : ∀ x, p (i x) = x) (hq : ∀ x, q (i x) = x)
    (x : H) : paired p q (i x) = comul (R := k) x := by
  rw [paired_apply, ← CoalgHomClass.map_comp_comul_apply i, TensorProduct.map_map]
  have e : p.toCoalgHom.toLinearMap ∘ₗ i.toCoalgHom.toLinearMap = LinearMap.id :=
    LinearMap.ext hp
  have f : q.toCoalgHom.toLinearMap ∘ₗ i.toCoalgHom.toLinearMap = LinearMap.id :=
    LinearMap.ext hq
  erw [e, f, TensorProduct.map_id]
  rfl

theorem quotientMap_apply (x : D) :
    quotientMap p q x = LinearMap.mul' k H (TensorProduct.map (S) LinearMap.id
      (paired p q x)) := by
  rw [paired_apply, TensorProduct.map_map]
  rfl

theorem conv_mem {A E : Type*} [Semiring A] [Algebra k A]
    [AddCommMonoid E] [Module k E] [Coalgebra k E]
    (s : Subalgebra k A) {f g : WithConv (E →ₗ[k] A)}
    (hf : ∀ x, f x ∈ s) (hg : ∀ x, g x ∈ s) (x : E) : (f * g) x ∈ s := by
  rw [(ℛ k x).convMul_apply]
  exact s.sum_mem fun _ _ => s.mul_mem (hf _) (hg _)

theorem diagonal_generates (s : Subalgebra k (B))
    (hδ : ∀ x : H, comul (R := k) x ∈ s) (hr : ∀ x : H, (r) x ∈ s) (z : B) : z ∈ s := by
  let i := toConv (LinearMap.id : H →ₗ[k] H)
  let j := toConv (S)
  have d : (δ₀).convPostcomp i = (l).convPostcomp i * (r).convPostcomp i :=
    (WithConv.ext (LinearMap.ext fun x => (paired_same (BialgHom.id k H) x).symm)).trans
      (paired_conv (BialgHom.id k H) (BialgHom.id k H))
  have c : (δ₀).convPostcomp i * (r).convPostcomp j = (l).convPostcomp i := by
    have e : i * j = 1 := LinearMap.id_mul_antipode
    rw [d, mul_assoc, ← map_mul, e, map_one, mul_one]
  have hl (x : H) : (l) x ∈ s := by
    change (l).convPostcomp i x ∈ s
    rw [← c]
    exact conv_mem s hδ (fun y => hr ((S) y)) x
  induction z with
  | add x y hx hy => exact s.add_mem hx hy
  | tmul a b =>
    have h := s.mul_mem (hl a) (hr b)
    simpa only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using h

/-- A pair with a common section is onto the tensor square exactly when
the convolution quotient is onto the original Hopf algebra. -/
theorem paired_surjective_iff (i : H →ₐc[k] D) (hp : ∀ x, p (i x) = x) (hq : ∀ x, q (i x) = x) :
    Function.Surjective (paired p q) ↔ Function.Surjective (quotientMap p q) := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h ((1 : H) ⊗ₜ[k] y)
    exact ⟨x, by rw [quotientMap_apply, hx, TensorProduct.map_tmul, LinearMap.mul'_apply,
      antipode_one, LinearMap.id_apply, one_mul]⟩
  · intro h z
    have hδ (x : H) : comul (R := k) x ∈ (paired p q).range :=
      ⟨i x, paired_diagonal p q i hp hq x⟩
    refine diagonal_generates (paired p q).range hδ (fun y => ?_) z
    obtain ⟨x, rfl⟩ := h y
    change (r).convPostcomp (toConv (quotientMap p q)) x ∈ _
    rw [← paired_cancel]
    refine conv_mem (paired p q).range (f := (δ₀).convPostcomp (N))
      (g := toConv (paired p q).toLinearMap) (fun t => hδ ((S) (p t))) (fun t => ⟨t, rfl⟩) x

end CatLib.QuantumDouble
