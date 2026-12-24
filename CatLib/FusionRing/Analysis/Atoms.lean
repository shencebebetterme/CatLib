/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:38:02 +08:00
-/
module

public import CatLib.FusionRing.Analysis.TripleTest

/-! # Atoms and their Fourier transforms

Liu, Palcoux and Wu, §§2–3. The normalized transform of a point mass
has norm one. Its dimension parameter is the square root of the
mass. All arguments work with real structure constants.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I : Type*}

def point (i : I) : I → ℂ := Pi.single i 1

theorem point_apply (i j : I) : point i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

@[simp] theorem point_self (i : I) : point i i = 1 := Pi.single_eq_same ..

theorem point_star (i : I) : star (point i) = point i := by
  rw [point,Pi.star_single,star_one]

theorem point_mul (i : I) (f : I → ℂ) : f * point i = f i • point i := by
  funext j
  by_cases h : j = i <;> simp [Pi.mul_apply,point_apply,h]

theorem point_nonneg (i : I) : 0 ≤ point i := Pi.single_nonneg.mpr zero_le_one

theorem point_ne_zero (i : I) : point i ≠ 0 := fun e =>
  one_ne_zero ((point_self i).symm.trans (congrFun e i))

variable {A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)

def weight (i : I) : ℝ := Real.sqrt (P.integral (point i)).re

theorem integral_point (i : I) :
    0 < P.weight i ∧ P.integral (point i) = (P.weight i : ℂ) ^ 2 := by
  obtain ⟨r,hr,t⟩ := P.integral_positive.2.2 _ (point_ne_zero i)
  rw [point_star,point_mul,point_self,one_smul] at t
  simp only [weight,t,Complex.ofReal_re,← Complex.ofReal_pow,Real.sq_sqrt hr.le,
    Real.sqrt_pos.mpr hr,and_self]

theorem weight_pos (i : I) : 0 < P.weight i := (P.integral_point i).1

theorem weight_ne_zero (i : I) : (P.weight i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (P.weight_pos i).ne'

theorem expand_points (f : I → ℂ) : f = ∑ i, f i • point i := by
  funext j
  simp [Finset.sum_apply,point_apply]

theorem integral_sum (f : I → ℂ) : P.integral f = ∑ i, (P.weight i : ℂ)^2 * f i := by
  conv_lhs => rw [expand_points f]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,(P.integral_point i).2,smul_eq_mul,mul_comm]

/-- The normalized Fourier transform of an atom. -/
def atom (i : I) : A := (P.weight i : ℂ)⁻¹ • P.fourier (point i)

theorem fourier_point (i : I) : P.fourier (point i) = (P.weight i : ℂ) • P.atom i :=
  (smul_inv_smul₀ (P.weight_ne_zero i) _).symm

theorem trace_fourier_point (x : A) (i : I) :
    P.trace (star x * P.fourier (point i)) =
      star (P.fourier.symm x i) * (P.weight i : ℂ)^2 := by
  conv_lhs => rw [← P.fourier.apply_symm_apply x]
  rw [P.plancherel,point_mul,map_smul,(P.integral_point i).2,Pi.star_apply,smul_eq_mul]

theorem trace_atom (x : A) (i : I) :
    P.trace (star x * P.atom i) = star (P.fourier.symm x i) * (P.weight i : ℂ) := by
  rw [atom,mul_smul_comm,map_smul,smul_eq_mul,trace_fourier_point]
  have := P.weight_ne_zero i
  field_simp

theorem atom_square (x : A) (i : I) :
    P.trace (star x * x * P.atom i) =
      star (P.squareFunction x i) * (P.weight i : ℂ) := by
  simpa only [squareFunction,star_mul,star_star] using P.trace_atom (star x * x) i

theorem star_fourier_point (i : I) :
    star (P.fourier (point i)) = P.fourier (point (P.dual i)) := by
  apply P.fourier.symm.injective
  funext j
  rw [P.conjugation,LinearEquiv.symm_apply_apply,point_apply,point_apply]
  have iff : P.dual j = i ↔ j = P.dual i :=
    ⟨fun e => by rw [← e,P.dual_involutive], fun e => by rw [e,P.dual_involutive]⟩
  rw [iff]
  split <;> simp

theorem weight_dual (i : I) : P.weight (P.dual i) = P.weight i := by
  have norm (j : I) : P.trace (star (P.fourier (point j)) * P.fourier (point j)) =
      P.integral (point j) := by
    rw [P.plancherel,point_star,point_mul,point_self,one_smul]
  unfold weight
  rw [← norm,← P.star_fourier_point,star_star,P.trace_positive.1,norm]

theorem atom_star (i : I) : star (P.atom i) = P.atom (P.dual i) := by
  rw [atom,atom,star_smul,P.star_fourier_point,P.weight_dual,Complex.star_def,
    map_inv₀,Complex.conj_ofReal]

theorem point_unit : point P.unit = P.fourier.symm 1 :=
  funext fun i => (point_apply _ _).trans (P.jones i).symm

theorem weight_unit : P.weight P.unit = 1 := by
  simp [weight,P.point_unit,P.normalized]

theorem atom_unit : P.atom P.unit = 1 := by
  simp [atom,P.point_unit,P.weight_unit]

theorem dual_unit : P.dual P.unit = P.unit := by
  have k := P.star_fourier_point P.unit
  rw [P.point_unit,LinearEquiv.apply_symm_apply,star_one] at k
  have eq := congrArg P.fourier.symm k
  rw [← P.point_unit,LinearEquiv.symm_apply_apply] at eq
  by_contra n
  have t := congrFun eq (P.dual P.unit)
  rw [point_self,point_apply,ite_eq_right n] at t
  exact zero_ne_one t

theorem atom_orthonormal (i j : I) :
    P.trace (star (P.atom i) * P.atom j) = if i = j then 1 else 0 := by
  rw [P.trace_atom,atom,map_smul,LinearEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul,
    point_apply,Complex.star_def,map_mul,map_inv₀,Complex.conj_ofReal]
  split
  · subst j
    simp [P.weight_ne_zero i]
  · rename_i h; simp [Ne.symm h]

end CatLib.FusionBialgebra
