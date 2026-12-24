/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:47:34 +08:00
-/
module

public import CatLib.FusionRing.Analysis.WeightedFourier

/-! # Weights and signs on the two-point algebra

The rays in Liu–Palcoux–Wu, Theorem 2.17, have to be positive as in
the proof. Definition 2.13 also permits the second atom to have mass
four. This example tests the dual Jones assertion of Proposition 2.35.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.TwoPoint
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Take the constant coefficient, and the signed difference coefficient. -/
def coefficients (a : Bool) : (Bool → ℂ) ≃ₗ[ℂ] (Bool → ℂ) where
  toFun x i := if i then (x a - x (!a)) / 2 else (x a + x (!a)) / 2
  invFun x j := if j = a then x false + x true else x false - x true
  map_add' x y := by ext1 i; cases i <;> simp <;> ring
  map_smul' r x := by ext1 i; cases i <;> simp <;> ring
  left_inv x := by ext1 i; cases a <;> cases i <;> simp <;> ring
  right_inv x := by ext1 i; cases a <;> cases i <;> simp

def table (a : Bool) := Module.Basis.ofEquivFun (coefficients a)

theorem entries (a i j : Bool) : table a i j = if i && (j != a) then -1 else 1 := by
  have h : table a i = fun j => if i && (j != a) then -1 else 1 := by
    apply (table a).repr.injective
    ext k
    rw [Module.Basis.repr_self_apply, table, Module.Basis.ofEquivFun_repr_apply]
    cases a <;> cases i <;> cases k <;> norm_num [coefficients]
  exact congrFun h j

theorem product (a i j : Bool) : table a i * table a j = table a (i ^^ j) := by
  ext1 k
  cases a <;> cases i <;> cases j <;> cases k <;> simp [entries]

def basis (a : Bool) : FusionAlgebraBasis Bool (Bool → ℂ) where
  basis := table a
  unit := false
  basis_unit := by ext1 k; simp [entries]
  dual := Equiv.refl _
  star_basis i := by ext1 k; simp [entries,apply_ite star]
  nonneg i j k := by rw [product,Module.Basis.repr_self_apply]; split <;> simp
  unit_coeff i j := by rw [product,Module.Basis.repr_self_apply]; cases i <;> cases j <;> simp

/-- Weights of the two Fourier rays are 1 and 2. -/
def weights : (basis false).Weights where
  value i := if i then 2 else 1
  pos i := by cases i <;> norm_num
  dual _ := rfl
  unit := rfl

def examplePair := weights.bialgebra

theorem signed_rays (i : Bool) :
    examplePair.fourier.symm ((basis true).basis i) =
      (if i then (-1 / 2 : ℂ) else 1) • point i := by
  apply examplePair.fourier.injective
  rw [LinearEquiv.apply_symm_apply,map_smul]
  change table true i = _ • weights.fourier _
  rw [weights.point_image]
  ext1 j
  cases i <;> cases j <;> norm_num [weights,basis,entries]

theorem distinct : (basis true).basis true ∉ Set.range (basis false).basis := by
  rintro ⟨i,hi⟩
  have h := congrFun hi false
  cases i <;> norm_num [basis,entries] at h

theorem image_one : examplePair.fourier 1 = fun j => if j then -1 else 3 := by
  change weights.fourier 1 = _
  rw [weights.fourier_eq,Fintype.sum_bool]
  ext1 j
  cases j <;> norm_num [weights,basis,entries]

/-- Even proportionality of the square fails. -/
theorem square_not_proportional (c : ℂ) :
    examplePair.fourier 1 * examplePair.fourier 1 ≠ c • examplePair.fourier 1 := by
  rw [image_one]
  intro e
  have h := congrFun e true
  have k := congrFun e false
  norm_num at h k
  have : (12 : ℂ) = 0 := by linear_combination (norm := ring) 3 * h + k
  norm_num at this

theorem no_dual_jones :
    ¬ ∃ (c : ℂ) (p : Bool → ℂ), p * p = p ∧ examplePair.fourier 1 = c • p := by
  rintro ⟨c,p,h,e⟩
  apply square_not_proportional c
  rw [e,smul_mul_assoc,mul_smul_comm,h]

end CatLib.FusionBialgebra.TwoPoint
