/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:27:07 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceDensity
public import CatLib.FusionRing.Analysis.HigherSchur

/-! # Positive rows of noncommutative fusion rings

Every diagonal matrix coefficient of a star representation is a positive
row, with dual labels for the convention in which the pairing is linear
in its second argument. If the representation has a separating vector,
every positive row occurs this way.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped TensorProduct ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
local notation "K" => ℂ ⊗[ℤ] A
local notation "b" => B.basis.baseChange ℂ

omit [Fintype I] in
theorem trace_basis (x : K) (i : I) :
    B.complexTrace (x * b i) = (b).repr x (B.dual i) := by
  have t : B.complexTrace.comp (LinearMap.mulRight ℂ (b i)) = (b).coord (B.dual i) := by
    apply (b).ext
    intro j
    change B.complexTrace (b j * b i) = (b).repr (b j) (B.dual i)
    rw [B.complexTrace_mul_basis,Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  exact DFunLike.congr_fun t x

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : (ℂ ⊗[ℤ] A) →ₐ[ℂ] Module.End ℂ V) (q : V → V →ₗ[ℂ] ℂ)
    (symm : ∀ u v, star (q u v) = q v u) (pos : ∀ u, 0 ≤ q u u)
    (adj : ∀ i u v, q u (R ((B.basis.baseChange ℂ) (B.dual i)) v) =
      q (R ((B.basis.baseChange ℂ) i) u) v)

include symm adj in
theorem adjoint_of_basis (a : K) (u v : V) :
    let := B.integralStar
    q u (R (star a) v) = q (R a u) v := by
  let := B.integralStar
  let := complexStarModule (A := A)
  rw [← (b).sum_repr a, ← symm v (R _ u)]
  simp only [star_sum,star_smul,complex_star_basis,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,star_mul',symm,adj]

/-- A coefficient on the complexified algebra, linear in the algebra variable. -/
def vectorState (v : V) : K →ₗ[ℂ] ℂ :=
  (q v).comp ((LinearMap.applyₗ v).comp R.toLinearMap)

include symm adj in
theorem vectorState_sandwich (v : V) (a x : K) :
    let := B.integralStar
    vectorState R q v (star a * x * a) = vectorState R q (R a v) x := by
  let := B.integralStar
  change q v (R _ v) = q _ (R _ _)
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    B.adjoint_of_basis R q symm adj]

include symm pos adj in
theorem vectorState_square (v : V) :
    let := B.integralStar
    (∀ a, vectorState R q v (star a) = star (vectorState R q v a)) ∧
    (∀ a, 0 ≤ vectorState R q v (star a * a)) := by
  let := B.integralStar
  constructor
  · intro a
    change q v (R _ v) = star (q v (R a v))
    rw [B.adjoint_of_basis R q symm adj,symm]
  · intro a
    change 0 ≤ q v (R _ v)
    rw [map_mul,Module.End.mul_apply,B.adjoint_of_basis R q symm adj]
    apply pos

include symm pos adj in
theorem vector_positiveRow (v : V) :
    B.PositiveRow (fun i => q v (R (b (B.dual i)) v)) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let : FiniteDimensional ℂ K := Module.Finite.of_basis (b)
  obtain ⟨s,h⟩ := B.vectorState_square R q symm pos adj v
  obtain ⟨z,hz⟩ := B.complexTrace_positive.positive_density _ s h
  refine ⟨z,fun i => ?_⟩
  have r := hz (b (B.dual i))
  rw [B.trace_basis,B.dual_involutive] at r
  exact r.symm

include symm pos adj in
theorem positiveRow_vector (definite : ∀ v, q v v = 0 → v = 0)
    (v : V) (sep : ∀ a, R a v = 0 → a = 0) {f : I → ℂ} (hf : B.PositiveRow f) :
    ∃ w : V, ∀ i, f i = q w (R (b (B.dual i)) w) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let : FiniteDimensional ℂ K := Module.Finite.of_basis (b)
  obtain ⟨s,h⟩ := B.vectorState_square R q symm pos adj v
  have strict (a : K) (ha : vectorState R q v (star a * a) = 0) : a = 0 := by
    change q v (R _ v) = 0 at ha
    rw [map_mul,Module.End.mul_apply,B.adjoint_of_basis R q symm adj] at ha
    exact sep a (definite _ ha)
  obtain ⟨z,hz⟩ := hf
  obtain ⟨a,ha⟩ := B.complexTrace_positive.translate_density _ s h strict z
  refine ⟨R a v,fun i => ?_⟩
  have r := ha (b (B.dual i))
  rw [B.vectorState_sandwich R q symm adj,B.trace_basis,B.dual_involutive,hz] at r
  exact r.symm

local notation "d" => (fun i => (B.fpDim (B.basis i) : ℂ))

theorem dualSchur_of_rows (u : B.IsUnital)
    (h : ∀ f g, B.PositiveRow f → B.PositiveRow g →
      B.PositiveRow (fun i => f i * g i / d i)) : B.HasDualSchur u := by
  let := B.integralStar
  intro x y
  obtain ⟨z,hz⟩ := h (fun i => (b).repr (star x * x) i) (fun i => (b).repr (star y * y) i)
    ⟨x,fun _ => rfl⟩ ⟨y,fun _ => rfl⟩
  refine ⟨z,(b).repr.injective ?_⟩
  ext i
  exact (B.dualConvolution_coeff u _ _ i).trans (hz i).symm

/-- In every arity the normalized moment of positive rows is nonnegative. -/
theorem row_moment_nonneg {u : B.IsUnital} (h : B.HasDualSchur u) {J : Type*} [Fintype J]
    (f : J → I → ℂ) (hf : ∀ j, B.PositiveRow (f j)) :
    0 ≤ ∑ i, d i ^ 2 * ∏ j, f j i / d i := by
  let δ := Complex.ofRealHom.comp (B.fpDimRingHom u (B.isTransitive_of_unital u))
  have row := B.positiveRow_prod h (B.character_positiveRow u δ) f hf
  apply le_of_le_of_eq (B.positiveRow_eval u row δ)
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
  change d i * _ / _ * d i = _
  ring

end CatLib.BasedRingData
