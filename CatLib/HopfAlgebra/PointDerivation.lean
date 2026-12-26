/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Lie algebra of an affine group scheme as the point derivations at the counit.
-/
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.HopfAlgebra.Convolution

@[expose] public section
/-! # The Lie algebra of an affine group scheme -/

noncomputable section

open Coalgebra TensorProduct

namespace HopfAlgebra

section

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The point derivations as a Lie subalgebra of the convolution algebra of linear forms. -/
def pointDerivationSubalgebra : LieSubalgebra k (WithConv (H →ₗ[k] k)) where
  carrier := {D | ∀ a b, D (a * b) = counit a * D b + D a * counit b}
  zero_mem' a b := by
    simp only [WithConv.ofConv_zero, LinearMap.zero_apply, mul_zero, zero_mul, add_zero]
  add_mem' {D D'} hD hD' a b := by
    simp only [Set.mem_ofPred_eq, WithConv.ofConv_add, LinearMap.add_apply] at *
    rw [hD, hD']; ring
  smul_mem' c D hD a b := by
    simp only [Set.mem_ofPred_eq, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul] at *
    rw [hD]; ring
  lie_mem' {D D'} hD hD' a b := by
    have key : ∀ {E E' : WithConv (H →ₗ[k] k)},
        (∀ a b, E (a * b) = counit a * E b + E a * counit b) →
        (∀ a b, E' (a * b) = counit a * E' b + E' a * counit b) →
        (E * E') (a * b) = counit a * (E * E') b + (E * E') a * counit b +
          E a * E' b + E' a * E b := by
      intro E E' hE hE'
      let ε : WithConv (H →ₗ[k] k) := WithConv.toConv (counit (R := k) (A := H))
      have hone : ε = 1 := WithConv.ofConv_injective (LinearMap.ext fun x ↦ rfl)
      let ev : WithConv (H →ₗ[k] k) → WithConv (H →ₗ[k] k) → H ⊗[k] H → k := fun F F' z ↦
        LinearMap.mul' k k (TensorProduct.map F.ofConv F'.ofConv z)
      have hev : ∀ F F' : WithConv (H →ₗ[k] k), ∀ c, ev F F' (comul c) = (F * F') c :=
        fun F F' c ↦ rfl
      have expand : ∀ z w : H ⊗[k] H, ev E E' (z * w) =
          ev ε ε z * ev E E' w + ev E E' z * ev ε ε w + ev E ε z * ev ε E' w +
            ev ε E' z * ev E ε w := by
        intro z w
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [ev, add_mul, map_add] at hx hy ⊢; rw [hx, hy]; ring
        | tmul x₁ x₂ =>
          induction w using TensorProduct.inductionOn with
          | add x y hx hy => simp only [ev, mul_add, map_add] at hx hy ⊢; rw [hx, hy]; ring
          | tmul y₁ y₂ =>
            simp only [ev, ε, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
              LinearMap.mul'_apply, hE, hE']
            ring
      rw [← hev, Bialgebra.comul_mul, expand, hev, hev, hev, hev, hev, hev, hev, hev, hone,
        one_mul, one_mul, mul_one]
      rfl
    simp only [Set.mem_ofPred_eq, Ring.lie_def, WithConv.ofConv_sub, LinearMap.sub_apply] at *
    rw [key hD hD', key hD' hD]
    ring

/-- The Lie algebra of the affine group scheme `G = Spec H` over the commutative ring `k`, for
a commutative Hopf algebra `H`: the linear forms `ξ` on `H` that satisfy the Leibniz rule at the
unit, `ξ (a b) = ε(a) ξ(b) + ξ(a) ε(b)`, where `ε` is the counit, with the commutator of the
convolution product `(ξ η)(f) = (ξ ⊗ η)(Δ f)` as bracket.  For a closed subgroup of `GL_n` the
form `ξ` corresponds to the matrix of its values at the coordinate functions, and the bracket
to the commutator of matrices.

See more: standard textbooks
Convention: the bracket is that of left-invariant derivations `(id ⊗ ξ) ∘ Δ`. -/
def PointDerivation : Type _ := pointDerivationSubalgebra k H

namespace PointDerivation

instance : AddCommGroup (PointDerivation k H) :=
  inferInstanceAs (AddCommGroup (pointDerivationSubalgebra k H))

instance : Module k (PointDerivation k H) :=
  inferInstanceAs (Module k (pointDerivationSubalgebra k H))

/-- The linear form underlying a point derivation. -/
def toForm : PointDerivation k H →ₗ[k] H →ₗ[k] k :=
  (WithConv.linearEquiv k _).toLinearMap ∘ₗ (pointDerivationSubalgebra k H).toSubmodule.subtype

variable {k H}

/-- The Leibniz rule at the unit. -/
theorem toForm_mul (ξ : PointDerivation k H) (a b : H) :
    toForm k H ξ (a * b) = counit a * toForm k H ξ b + toForm k H ξ a * counit b :=
  Subtype.property ξ a b

/-- Two point derivations with the same values are equal. -/
@[ext]
theorem ext {ξ η : PointDerivation k H} (h : ∀ a, toForm k H ξ a = toForm k H η a) : ξ = η :=
  Subtype.ext (WithConv.ofConv_injective (LinearMap.ext h))

/-- A point derivation from a linear form with the Leibniz rule. -/
def mk (f : H →ₗ[k] k) (hf : ∀ a b, f (a * b) = counit a * f b + f a * counit b) :
    PointDerivation k H :=
  ⟨WithConv.toConv f, hf⟩

/-- A point derivation kills one. -/
theorem toForm_one (ξ : PointDerivation k H) : toForm k H ξ 1 = 0 := by
  simpa [Bialgebra.counit_one] using toForm_mul ξ 1 1

end PointDerivation

end

section Conjugation

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- Right translation of functions by a point `g`: `f ↦ (x ↦ f (x g))`. -/
def rightShift (g : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id k H) g).comp (Bialgebra.comulAlgHom k H))

/-- The inverse of a point. -/
def pointInv (g : H →ₐ[k] k) : H →ₐ[k] k :=
  g.comp (HopfAlgebra.antipodeAlgHom k H)

/-- A point evaluated at a right translate. -/
theorem apply_rightShift (g h : H →ₐ[k] k) (f : H) :
    h (rightShift g f) = (WithConv.toConv h * WithConv.toConv g).ofConv f := by
  rw [AlgHom.convMul_apply]
  simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) f using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [mul_comm]

end Conjugation

section Finite

variable (k : Type*) [Field k] (H : Type*) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The Lie algebra of an affine algebraic group over a field is finite dimensional: a point
derivation is determined by its values at finitely many algebra generators. -/
instance PointDerivation.instFinite : Module.Finite k (PointDerivation k H) := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k H›.out
  let ev : PointDerivation k H →ₗ[k] (↥s → k) :=
    LinearMap.pi fun a ↦ (LinearMap.applyₗ (a : H)) ∘ₗ PointDerivation.toForm k H
  refine Module.Finite.of_injective ev fun ξ η h ↦ PointDerivation.ext fun a ↦ ?_
  have ha : a ∈ Algebra.adjoin k (s : Set H) := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact congrFun h ⟨x, hx⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, toForm_one, toForm_one]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [toForm_mul, toForm_mul, hx, hy]

end Finite

end HopfAlgebra
