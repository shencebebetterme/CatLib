/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:55:21 +08:00
-/
module

public import CatLib.Modular.FormalCodegree
public import CatLib.Modular.CategoricalVerlinde
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Positivity of a shifted fusion matrix from its Hopf-link eigenvalues -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "S" => r.sMatrix ℂ

include hm in
theorem fusion_shift_posSemidef (z : SimpleClass C)
    (pos : ∀ i, 0 ≤ S z i / d i + 1) :
    PosSemidef ((Nat.castRingHom ℂ).mapMatrix (fusionMatrix ℂ z.rep) + 1) := by
  let a : ℝ := ∑ j : L, ‖d j‖ ^ 2
  have nz : 0 < a := Finset.sum_pos' (fun _ _ => by positivity)
    ⟨z,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr (ribbonSimpleDimension_ne_zero r z)) _⟩
  let M := (Nat.castRingHom ℂ).mapMatrix (fusionMatrix ℂ z.rep)
  have e : diagonal (fun i => S z i / d i + 1) * S = S * (M+1) := by
    rw [show diagonal (fun i => S z i / d i + 1) = diagonal (fun i => S z i / d i) + 1 by
      ext i j
      by_cases h : i = j <;> simp [h]]
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
    exact congrArg (· + S) (sMatrix_mul_fusionMatrix r z).symm
  have t := (posSemidef_diagonal_iff.mpr pos).conjTranspose_mul_mul_same (S)
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,modular_sMatrix_conjTranspose_mul r hm,
    Matrix.smul_mul,Matrix.one_mul] at t
  have h : 0 < (a:ℂ) := by exact_mod_cast nz
  have u := t.smul (show 0 ≤ (a:ℂ)⁻¹ from inv_nonneg.mpr h.le)
  rwa [inv_smul_smul₀ h.ne'] at u

end

/-- Test against a difference of two basis vectors. Equality gives a
relation on the entire column, even if the form is singular. -/
theorem difference_bound {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (ps : M.PosSemidef) (u z i : ι) (f n d : ℕ) (hf : 0 < f)
    (v : M z z - M z u - (M u z - M u u) = f)
    (w : M i z - M i u = n) (a : M i i = d) :
    n^2 ≤ f*d ∧ (n^2 = f*d → ∀ j, (f:ℂ) * M j i = n * (M j z - M j u)) := by
  let e : ι → ι → ℂ := fun j : ι => (Pi.single j (1 : ℂ))
  let x := (f:ℂ) • e i - (n:ℂ) • (e z - e u)
  have adj : M z i - M u i = n := by
    simpa only [star_sub,ps.isHermitian.apply,star_natCast] using congrArg star w
  have val : star x ⬝ᵥ M *ᵥ x = (f:ℂ) * (f*d - (n:ℂ)^2) := by
    simp only [x,e,star_sub,star_smul,star_natCast,Pi.star_single,star_one,mulVec_sub,
      mulVec_smul,mulVec_single_one,sub_dotProduct,smul_dotProduct,single_dotProduct,
      one_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,col_apply]
    rw [w,a]
    linear_combination -(f:ℂ)*n*adj + (n:ℂ)^2*v
  have p := ps.dotProduct_mulVec_nonneg x
  rw [val] at p
  have t : 0 ≤ (f:ℝ) * (f*d - (n:ℝ)^2) := by exact_mod_cast p
  have h := nonneg_of_mul_nonneg_right t (by positivity)
  refine ⟨by exact_mod_cast sub_nonneg.mp h,fun eq j => ?_⟩
  have z0 : M *ᵥ x = 0 := ps.dotProduct_mulVec_zero_iff.mp (by
    rw [val,show (n:ℂ)^2 = f*d by exact_mod_cast eq,sub_self,mul_zero])
  simpa only [x,e,mulVec_sub,mulVec_smul,mulVec_single_one,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,col_apply,Pi.zero_apply,sub_eq_zero] using congrFun z0 j

end CatLib.FusionCenter
