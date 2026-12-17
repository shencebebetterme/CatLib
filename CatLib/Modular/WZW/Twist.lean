/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:41:26 +08:00
-/
module

public import CatLib.Modular.WZW.BasicForm

/-! # Casimir and conformal twist of a WZW weight

In the convention with squared length two for long roots, the
conformal twist is `exp(π i (λ, λ + 2ρ) / (k + h∨))`. We compute the
pairing using the integral dual of the coroot lattice and the basic form.
The Gram matrix of simple coroots gives a linear system for numerical
specializations. See Bakalov–Kirillov §3.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW

/-- The Weyl vector `ρ` has all Dynkin coordinates equal to one. -/
def DynkinType.weylVector (t : DynkinType) : t.levelForm.lattice :=
  t.dynkinCoordinates.symm (fun _ => 1)

theorem DynkinType.weylVector_pairing (t : DynkinType) (i : Fin t.rank) :
    t.levelForm.form t.weylVector (Pi.single i 1) = 1 := by
  rw [← t.dynkinCoordinates_apply, weylVector, Equiv.apply_symm_apply, Int.cast_one]

namespace Weight
variable {t : DynkinType} {k : ℕ}

/-- The weight vector in the integral dual of the coroot lattice. -/
def vector (a : Weight t k) : t.levelForm.lattice :=
  t.dynkinCoordinates.symm (fun i => (a.val i : ℤ))

theorem vector_pairing (a : Weight t k) (i : Fin t.rank) :
    t.levelForm.form a.vector (Pi.single i 1) = (a.val i : ℝ) := by
  rw [← t.dynkinCoordinates_apply, vector, Equiv.apply_symm_apply, Int.cast_natCast]

/-- The quadratic Casimir eigenvalue `(λ, λ + 2ρ)` in the basic form. -/
def casimir (a : Weight t k) : ℝ :=
  t.levelForm.form a.vector (a.vector.val + (2 : ℝ) • t.weylVector.val)

/-- The WZW twist with the positive-exponent convention. -/
def twist (a : Weight t k) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (a.casimir : ℂ) / ((k : ℂ) + t.dualCoxeter))

@[simp] theorem norm_twist (a : Weight t k) : ‖a.twist‖ = 1 := by
  rw [twist, show (Real.pi : ℂ) * Complex.I * (a.casimir : ℂ) /
      ((k : ℂ) + t.dualCoxeter) =
      ((Real.pi * a.casimir / ((k : ℝ) + t.dualCoxeter) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem twist_ne_zero (a : Weight t k) : a.twist ≠ 0 := Complex.exp_ne_zero _

private theorem expand (x : Fin t.rank → ℝ) :
    ∑ i, x i • (Pi.single i 1 : Fin t.rank → ℝ) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- If `xᵢ` are the simple-coroot coordinates of a weight with Dynkin
labels `aⱼ`, then `∑ i, xᵢ B(αᵢ∨,αⱼ∨) = aⱼ`. -/
theorem vector_system (a : Weight t k) (j : Fin t.rank) :
    ∑ i, a.vector.val i * ((t.corootScale i : ℝ) * (t.cartan i j : ℝ)) = a.val j := by
  have h := congrArg (fun x => t.levelForm.form x (Pi.single j 1))
    (expand (t := t) a.vector.val)
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    DynkinType.levelForm_entry, a.vector_pairing] using h

/-- Pairing the simple-coroot expansion of `λ` with `λ + 2ρ` gives
`∑ i, xᵢ (aᵢ + 2)`. -/
theorem casimir_eq_sum (a : Weight t k) :
    a.casimir = ∑ i, a.vector.val i * ((a.val i : ℝ) + 2) := by
  let y := a.vector.val + (2 : ℝ) • t.weylVector.val
  have h := congrArg (t.levelForm.form y) (expand (t := t) a.vector.val)
  rw [casimir, t.levelForm.symmetric.eq]
  refine h.symm.trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  simp only [y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    a.vector_pairing, t.weylVector_pairing, smul_eq_mul, mul_one]

@[simp] theorem vector_vacuum (t : DynkinType) (k : ℕ) : (vacuum t k).vector = 0 := by
  apply t.dynkinCoordinates.injective
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [t.dynkinCoordinates_apply, t.dynkinCoordinates_apply, vector_pairing]
  simp [vacuum]

@[simp] theorem casimir_vacuum (t : DynkinType) (k : ℕ) : (vacuum t k).casimir = 0 := by
  simp [casimir]

@[simp] theorem twist_vacuum (t : DynkinType) (k : ℕ) : (vacuum t k).twist = 1 := by
  simp [twist]

/-- The basic form makes the `A₁` Casimir of weight `n` equal to `n(n+2)/2`. -/
theorem casimir_A1 (a : Weight (.A 1) k) :
    a.casimir = (a.val 0 : ℝ) * ((a.val 0 : ℝ) + 2) / 2 := by
  have h := a.vector_system 0
  change (∑ i : Fin 1, a.vector.val i *
    (((DynkinType.A 1).corootScale i : ℝ) * ((DynkinType.A 1).cartan i 0 : ℝ))) = _ at h
  rw [Fin.sum_univ_one, DynkinType.cartan_diag] at h
  have he : a.vector.val 0 = (a.val 0 : ℝ) / 2 := by
    norm_num [DynkinType.corootScale, DynkinType.d, DynkinType.lacing] at h
    linarith
  rw [casimir_eq_sum, Fin.sum_univ_one, he]
  ring

/-- In long-root-first order the inverse Gram matrix of `G₂` coroots
has rows `(2,1)` and `(1,2/3)`. -/
theorem casimir_G₂ (a : Weight .G₂ k) :
    a.casimir = (2 * (a.val 0 : ℝ) + a.val 1) * ((a.val 0 : ℝ) + 2) +
      ((a.val 0 : ℝ) + 2 * a.val 1 / 3) * ((a.val 1 : ℝ) + 2) := by
  have h := a.vector_system 0
  have g := a.vector_system 1
  norm_num [DynkinType.rank, Fin.sum_univ_two, DynkinType.corootScale, DynkinType.d,
    DynkinType.lacing, DynkinType.cartan, CartanMatrix.G₂] at h g
  have h₀ : a.vector.val 0 = 2 * (a.val 0 : ℝ) + a.val 1 := by linarith
  have h₁ : a.vector.val 1 = (a.val 0 : ℝ) + 2 * a.val 1 / 3 := by linarith
  rw [casimir_eq_sum, Fin.sum_univ_two, h₀, h₁]

end Weight
end CatLib.WZW
end
