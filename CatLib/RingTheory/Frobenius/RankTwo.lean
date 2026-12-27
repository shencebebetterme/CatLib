/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:44:14 +08:00
-/
module

public import CatLib.RingTheory.Frobenius.Quadratic
public import CatLib.RingTheory.Frobenius.Comultiplication
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # The universal commutative Frobenius algebra of rank two

In the presentation X² = hX+t the basic trace extracts the coefficient
of X. The dual bases are (1,X) and (X−h,1). Twisting the trace by a unit
multiplies the first factor of the coproduct by the inverse unit.

See Khovanov, *Link homology and Frobenius extensions*, and quantum-topology
4934c65, R0739 (Anthropic PBC, Apache-2.0).
-/

@[expose] public section
noncomputable section
namespace Frobenius.RankTwo
open Coalgebra TensorProduct QuadraticAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev Parameters := MvPolynomial (Fin 2) ℤ
abbrev h : Parameters := MvPolynomial.X 0
abbrev t : Parameters := MvPolynomial.X 1
abbrev Universal := QuadraticAlgebra Parameters t h

variable (R : Type*) [CommRing R] [Algebra Parameters R]

/-- The algebra after specializing the two parameters. -/
abbrev Fiber := R ⊗[Parameters] Universal

/-- The universal trace after extension of scalars. -/
def trace : Fiber R →ₗ[R] R :=
  (AlgebraTensorModule.rid Parameters R R).toLinearMap ∘ₗ
    (QuadraticAlgebra.imₗ (R := Parameters) (a := t) (b := h)).baseChange R

def p : Fin 2 → Fiber R := ![1, 1 ⊗ₜ[Parameters] ⟨0,1⟩]
def q : Fin 2 → Fiber R := ![1 ⊗ₜ[Parameters] ⟨-h,1⟩, 1]

theorem left (a : Fiber R) :
    ∑ i, trace R (a * p R i) • q R i = a := by
  apply (baseChangeEquiv R t h).injective
  have ht (z : Fiber R) : trace R z = (baseChangeEquiv R t h z).im :=
    (im_baseChangeEquiv z).symm
  rw [Fin.sum_univ_two]
  apply QuadraticAlgebra.ext <;>
    simp [ht,p,q,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  ring

theorem right (a : Fiber R) :
    ∑ i, trace R (q R i * a) • p R i = a := by
  apply (baseChangeEquiv R t h).injective
  have ht (z : Fiber R) : trace R z = (baseChangeEquiv R t h z).im :=
    (im_baseChangeEquiv z).symm
  rw [Fin.sum_univ_two]
  apply QuadraticAlgebra.ext <;>
    simp [ht,p,q,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

/-- The counit twisted by a unit in the specialized algebra. -/
def twistedTrace (y : (Fiber R)ˣ) : Fiber R →ₗ[R] R :=
  trace R ∘ₗ LinearMap.mulLeft R y.val

theorem twisted_left (y : (Fiber R)ˣ) (a : Fiber R) :
    ∑ i, twistedTrace R y (a * ((y⁻¹).val * p R i)) • q R i = a := by
  simpa only [twistedTrace,LinearMap.comp_apply, LinearMap.mulLeft_apply,
    mul_left_comm y.val a, ← mul_assoc y.val, Units.mul_inv, one_mul] using left R a

theorem twisted_right (y : (Fiber R)ˣ) (a : Fiber R) :
    ∑ i, twistedTrace R y (q R i * a) • ((y⁻¹).val * p R i) = a := by
  simp only [twistedTrace,LinearMap.comp_apply, LinearMap.mulLeft_apply,
    mul_left_comm y.val (q R _), ← mul_smul_comm, ← Finset.mul_sum, right]
  rw [← mul_assoc,Units.inv_mul,one_mul]

/-- The specialization of F₅ twisted by y. The untwisted fiber uses y = 1. -/
@[instance_reducible] def fiberCoalgebra (y : (Fiber R)ˣ) : Coalgebra R (Fiber R) :=
  coalgebraOfDualSums (twistedTrace R y) (fun i => (y⁻¹).val * p R i) (q R)
    (twisted_left R y) (twisted_right R y)

theorem isFrobenius (y : (Fiber R)ˣ) :
    letI := fiberCoalgebra R y
    IsFrobenius R (Fiber R) :=
  isFrobenius_of_dual_sums (twistedTrace R y) (fun i => (y⁻¹).val * p R i) (q R)
    (twisted_left R y) (twisted_right R y)

theorem twist_comul (y : (Fiber R)ˣ) (x : Fiber R) :
    (fiberCoalgebra R y).comul x = (fiberCoalgebra R 1).comul ((y⁻¹).val * x) := by
  change coproduct R (fun i => (y⁻¹).val * p R i) (q R) x =
    coproduct R (fun i => ((1 : (Fiber R)ˣ)⁻¹).val * p R i) (q R) _
  simp [coproduct_apply,mul_left_comm x, mul_assoc]

section Classification
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A perfect trace on a free commutative algebra of rank two determines a
unique Frobenius coproduct and is a unit twist of the universal trace. -/
theorem exists_baseChange_twist (b : Module.Basis (Fin 2) R A)
    (ε : A →ₗ[R] R) (he : Function.Bijective ((LinearMap.mul R A).compr₂ ε)) :
    (∃! Δ : A →ₗ[R] A ⊗[R] A, ∃ C : Coalgebra R A,
      C.comul = Δ ∧ C.counit = ε ∧ @IsFrobenius R A _ _ _ _ _ C.toCoalgebraStruct) ∧
    ∃ ψ : Parameters →+* R, letI := ψ.toAlgebra
      ∃ (e : Fiber R ≃ₐ[R] A) (y : (Fiber R)ˣ), ∀ x, ε (e x) = twistedTrace R y x := by
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  have gen (a b : R) : ∃ ψ : Parameters →+* R, ψ h = a ∧ ψ t = b :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) ![a,b], by simp [h], by simp [t]⟩
  refine ⟨existsUnique_comul ε he, ?_⟩
  obtain ⟨ψ,e,y,hy⟩ := exists_baseChange_twisted_trace h t gen ⟨b⟩ ε he
  let := ψ.toAlgebra
  refine ⟨ψ,e,Units.map e.symm.toAlgHom.toRingHom.toMonoidHom y,fun x => ?_⟩
  rw [hy,map_mul,e.symm_apply_apply]
  rfl

/-- **Khovanov's rank-two universality theorem.** An algebra isomorphism
from a twist of a specialization of F₅ carries both the counit and the
coproduct to those of the given commutative Frobenius algebra. -/
theorem classification [Coalgebra R A] [IsFrobenius R A]
    (b : Module.Basis (Fin 2) R A) :
    ∃ ψ : Parameters →+* R, letI := ψ.toAlgebra
      ∃ (e : Fiber R ≃ₐ[R] A) (y : (Fiber R)ˣ),
        (∀ x, counit (R := R) (e x) = (fiberCoalgebra R y).counit x) ∧
        ∀ x, comul (R := R) (e x) =
          TensorProduct.map e.toLinearMap e.toLinearMap ((fiberCoalgebra R y).comul x) := by
  obtain ⟨ψ,e,y,he⟩ := (exists_baseChange_twist b counit
    IsFrobenius.compr₂_mul_counit_bijective).2
  let := ψ.toAlgebra
  refine ⟨ψ,e,y,he,fun x => ?_⟩
  let u (i : Fin 2) := (y⁻¹).val * p R i
  have hp (a : A) : ∑ i, counit (R := R) (a * e (u i)) • e (q R i) = a := by
    obtain ⟨z,rfl⟩ := e.surjective a
    simp only [← map_mul,he, ← map_smul, ← map_sum]
    exact congrArg e (twisted_left R y z)
  rw [comul_eq_of_dual_sums (fun i => e (u i)) (fun i => e (q R i)) hp]
  change _ = TensorProduct.map e.toLinearMap e.toLinearMap (coproduct R u (q R) x)
  simp [coproduct_apply]

end Classification
end Frobenius.RankTwo
