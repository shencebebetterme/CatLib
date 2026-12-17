/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:11:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylProduct

/-! # Transport at a simple root reversed by a Weyl word

Remove the final reflection on the source side. The remaining linear
equivalence transports the two rank-one actions, including all divided
powers. The proof cancels only invertible toral eigenvalues.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι} {l : List ι} {j i : ι}

/-- The action on the generating strings of a word sending `αⱼ` to `−αᵢ`. -/
structure Opposes (D : Datum k ι) (l : List ι) (j i : ι) : Prop where
  param : D.param j = D.param i
  coord : ∀ a, degree D l a i = -a j
  action : ∀ (X : WeightModule D) (hX : X.HasIntegralWeights) (s : Half) (n : ℕ) (x : X.obj.V),
    word X hX l (X.obj.ρ (dp D s j n) x) =
      X.obj.ρ (reflectedDP D i s i n) (word X hX l x)

namespace Opposes
variable (h : Opposes D l j i) (X : WeightModule D) (hX : X.HasIntegralWeights)

/-- Transport from the source node to its opposite. -/
def transfer (l : List ι) (j : ι) : X.obj.V ≃ₗ[k] X.obj.V :=
  (equiv X j hX).symm.trans (word X hX l)

local notation "T" => transfer X hX l j
include h

theorem degree_eq (a : ι → ℤ) : degree D l (reflectedDegree D j a) i = a j := by
  rw [h.coord, reflectedDegree_self, neg_neg]

omit h in
theorem transfer_weight {a : ι → ℤ} {x : X.obj.V} (hx : X.p.proj a x = x) :
    HasWeight D X.obj (degree D l (reflectedDegree D j a)) (T x) := by
  apply X.hasWeight_of_proj
  have e : X.p.proj (reflectedDegree D j a) ((equiv X j hX).symm x) =
      (equiv X j hX).symm x := by
    apply (equiv X j hX).injective
    rw [equiv_apply, ← proj, reflectedDegree_twice, ← equiv_apply j hX, LinearEquiv.apply_symm_apply, hx]
  rw [transfer, LinearEquiv.trans_apply, word_proj, e]

theorem torus_pow (n : ℕ) (x : X.obj.V) :
    T (X.obj.ρ (specialize D (torus D j)^n) x) =
      X.obj.ρ (specialize D (torus D i)^n) (T x) := by
  suffices e : (T).toLinearMap * X.obj.ρ (specialize D (torus D j)^n) =
      X.obj.ρ (specialize D (torus D i)^n) * (T).toLinearMap from LinearMap.congr_fun e x
  apply X.p.basis.ext
  intro b
  have hx : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
    eigen_pow _ (X.hasWeight_of_proj hx j), eigen_pow _ (transfer_weight (l := l) (j := j) X hX hx i),
    map_smul, h.degree_eq, h.param]

theorem torusInv_pow (n : ℕ) (x : X.obj.V) :
    T (X.obj.ρ (specialize D (torusInv D j)^n) x) =
      X.obj.ρ (specialize D (torusInv D i)^n) (T x) := by
  suffices e : (T).toLinearMap * X.obj.ρ (specialize D (torusInv D j)^n) =
      X.obj.ρ (specialize D (torusInv D i)^n) * (T).toLinearMap from LinearMap.congr_fun e x
  apply X.p.basis.ext
  intro b
  have hx : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
    eigen_pow _ ((X.hasWeight_of_proj hx).torusInv_apply j),
    eigen_pow _ ((transfer_weight (l := l) (j := j) X hX hx).torusInv_apply i), map_smul, h.degree_eq, h.param]

theorem transfer_reflected (s : Half) (n : ℕ) (x : X.obj.V) :
    T (X.obj.ρ (reflectedDP D j s j n) x) =
      X.obj.ρ (reflectedDP D i s i n) (T x) := by
  obtain ⟨y,rfl⟩ := (equiv X j hX).surjective x
  rw [equiv_apply, ← dp_apply j hX, transfer, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    ← equiv_apply j hX, ← equiv_apply j hX, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, h.action]

theorem transfer_dp (s : Half) (n : ℕ) (x : X.obj.V) :
    T (X.obj.ρ (dp D s j n) x) = X.obj.ρ (dp D s i n) (T x) := by
  suffices e : (T).toLinearMap * X.obj.ρ (dp D s j n) =
      X.obj.ρ (dp D s i n) * (T).toLinearMap from LinearMap.congr_fun e x
  apply X.p.basis.ext
  intro b
  have hx : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearEquiv.coe_coe]
  have ht := h.transfer_reflected X hX (flip s) n (X.p.basis b)
  cases s
  · simp only [flip, reflectedDP, ite_true, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, eigen_pow _ (X.hasWeight_of_proj hx j),
      eigen_pow _ (transfer_weight (l := l) (j := j) X hX hx i), h.degree_eq, h.param] at ht
    exact smul_right_injective _ (pow_ne_zero _ (Units.ne_zero _)) <|
      smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) ht
  · simp only [flip, reflectedDP, ite_true, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, eigen_pow _ ((X.hasWeight_of_proj hx).torusInv_apply j),
      eigen_pow _ ((transfer_weight (l := l) (j := j) X hX hx).torusInv_apply i), h.degree_eq, h.param] at ht
    exact smul_right_injective _ (pow_ne_zero _ (Units.ne_zero _)) <|
      smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) ht

end Opposes
end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
