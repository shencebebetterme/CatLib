/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:25:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TracePairing
public import Mathlib.LinearAlgebra.Contraction

/-! # Characterizing the diagonal tensor by product traces

In §8.2 of Hexagon 2612.01644v2, closing an endomorphism against `a ⊠ b`
gives `D * tr(a ≫ b)`. The linear algebra here identifies that endomorphism
in `End(V) ⊗ End(V)` and makes its independence of dual bases explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Module FusionCenter
open scoped TensorProduct

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C)

/-- Pairing the first factor with `a` sends `f ⊗ g` to `tr(a ≫ f) • g`. -/
def traceContraction (V : C) :
    (V ⟶ V) ⊗[k] (V ⟶ V) ≃ₗ[k] (V ⟶ V) →ₗ[k] (V ⟶ V) :=
  (TensorProduct.congr (tracePairingEquiv k p V) (LinearEquiv.refl k (V ⟶ V))).trans
    (dualTensorHomEquiv k (V ⟶ V) (V ⟶ V))

/-- The scalar multiple `D` of the inverse trace tensor on `End(V)`. -/
def traceTensor (V : C) (D : k) : (V ⟶ V) ⊗[k] (V ⟶ V) :=
  let b := finBasis k (V ⟶ V)
  D • ∑ i, b i ⊗ₜ[k] traceDualBasis k p b i

variable {V : C} {ι : Type*} [Fintype ι]

@[simp] theorem traceContraction_tmul (f g a : V ⟶ V) :
    traceContraction k p V (f ⊗ₜ[k] g) a = comparisonTrace k p.iso V (a ≫ f) • g := rfl

/-- Contracting any trace-dual sum against `a` returns `D • a`. -/
theorem traceContraction_sum (D : k) {f g : ι → (V ⟶ V)} (h : TraceDual k p f g)
    (a : V ⟶ V) :
    traceContraction k p V (D • ∑ i, f i ⊗ₜ[k] g i) a = D • a := by
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    traceContraction_tmul, comparisonTrace_cyclic k p.iso a]
  exact congrArg (D • ·) (h a)

@[simp] theorem traceContraction_traceTensor (D : k) (a : V ⟶ V) :
    traceContraction k p V (traceTensor k p V D) a = D • a :=
  traceContraction_sum k p D (traceDual_traceDualBasis k p (finBasis k (V ⟶ V))) a

/-- Every choice of dual bases gives the same diagonal tensor. -/
theorem traceTensor_eq_sum (D : k) {f g : ι → (V ⟶ V)} (h : TraceDual k p f g) :
    traceTensor k p V D = D • ∑ i, f i ⊗ₜ[k] g i := by
  apply (traceContraction k p V).injective
  apply LinearMap.ext
  intro a
  rw [traceContraction_traceTensor, traceContraction_sum k p D h]

/-- The product trace against `a ⊗ b`, computed by contracting the two factors in order. -/
def traceTest (T : (V ⟶ V) ⊗[k] (V ⟶ V)) (a b : V ⟶ V) : k :=
  tracePairingEquiv k p V (traceContraction k p V T a) b

@[simp] theorem traceTest_tmul (f g a b : V ⟶ V) :
    traceTest k p (f ⊗ₜ[k] g) a b =
      comparisonTrace k p.iso V (a ≫ f) * comparisonTrace k p.iso V (b ≫ g) := by
  rw [traceTest, traceContraction_tmul, map_smul, LinearMap.smul_apply]
  rfl

/-- The traces against all pure tensors distinguish arbitrary tensors. -/
theorem traceTest_ext {S T : (V ⟶ V) ⊗[k] (V ⟶ V)}
    (eq : ∀ a b, traceTest k p S a b = traceTest k p T a b) : S = T := by
  apply (traceContraction k p V).injective
  apply LinearMap.ext
  intro a
  apply (tracePairingEquiv k p V).injective
  exact LinearMap.ext (eq a)

@[simp] theorem traceTest_traceTensor (D : k) (a b : V ⟶ V) :
    traceTest k p (traceTensor k p V D) a b = D * comparisonTrace k p.iso V (a ≫ b) := by
  rw [traceTest, traceContraction_traceTensor, map_smul, LinearMap.smul_apply,
    comparisonTrace_cyclic k p.iso a b]
  rfl

/-- The product trace identity `tr((a ⊠ b)T) = D * tr(a ≫ b)` uniquely specifies
the diagonal tensor. -/
theorem traceTest_iff (D : k) (T : (V ⟶ V) ⊗[k] (V ⟶ V)) :
    (∀ a b, traceTest k p T a b = D * comparisonTrace k p.iso V (a ≫ b)) ↔
      T = traceTensor k p V D := by
  constructor
  · intro h
    exact traceTest_ext k p fun a b => (h a b).trans (traceTest_traceTensor k p D a b).symm
  · rintro rfl
    exact traceTest_traceTensor k p D

end CatLib.Frobenius
