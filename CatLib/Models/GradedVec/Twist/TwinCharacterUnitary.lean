/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:08:51 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinCharacterHom
public import CatLib.GroupTheory.UnitaryCochain
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Unitary multipliers and the Hermitian character pairing

A finite projective action with `|α| = 1` preserves the positive definite
form obtained by averaging any Hermitian inner product. Hence the inverse
transport has character `conj χ`, even if no inner product was initially chosen.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical ComplexOrder Matrix ComplexConjugate

/-- If a finite projective right action has `U(1)`-valued multiplier `α`, then
`tr(rₓ⁻¹) = conj(tr(rₓ))`. The averaged Gram matrix `M = ∑ y, rᵧᴴ rᵧ`
satisfies `rₓᴴ M rₓ = M`. -/
theorem ProjectiveRightAction.trace_symm {H V : Type*} [Group H] [Fintype H]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {α : H → H → ℂˣ}
    (r : ProjectiveRightAction α V) (u : ∀ x y, ‖(α x y : ℂ)‖ = 1) (x : H) :
    LinearMap.trace ℂ V (r.act x).symm.toLinearMap =
      star (LinearMap.trace ℂ V (r.act x).toLinearMap) := by
  let b := Module.finBasis ℂ V
  let A := fun y => LinearMap.toMatrix b b (r.act y).toLinearMap
  let B := fun y => LinearMap.toMatrix b b (r.act y).symm.toLinearMap
  have ab (y) : A y * B y = 1 := by
    unfold A B
    rw [← LinearMap.toMatrix_comp b b b, LinearEquiv.comp_symm, LinearMap.toMatrix_id]
  have ba (y) : B y * A y = 1 := by
    unfold A B
    rw [← LinearMap.toMatrix_comp b b b, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  let M := ∑ y : H, (A y)ᴴ * A y
  have pos : M.PosDef := by
    refine Matrix.posDef_sum Finset.univ_nonempty fun y _ =>
      Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit ?_)
    exact ⟨⟨A y, B y, ab y, ba y⟩, rfl⟩
  have product (y) : A y * A x = (α x y : ℂ) • A (x*y) := by
    have e : (r.act y).toLinearMap ∘ₗ (r.act x).toLinearMap =
        (α x y : ℂ) • (r.act (x*y)).toLinearMap := LinearMap.ext (r.comp x y)
    unfold A
    rw [← LinearMap.toMatrix_comp b b b, e, map_smul]
  have inv : (A x)ᴴ * M * A x = M := by
    unfold M
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft x) (fun y => (A y)ᴴ * A y))
    refine Finset.sum_congr rfl fun y _ => ?_
    have cancel : star (α x y : ℂ) * (α x y : ℂ) = 1 := by
      change conj (α x y : ℂ) * (α x y : ℂ) = 1
      rw [Complex.conj_mul', u, Complex.ofReal_one, one_pow]
    change _ = (A (x*y))ᴴ * A (x*y)
    rw [← mul_assoc, mul_assoc ((A x)ᴴ * (A y)ᴴ), ← Matrix.conjTranspose_mul,
      product, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, cancel, one_smul]
  have intertwine : M * B x = (A x)ᴴ * M := by
    calc
      _ = ((A x)ᴴ * M * A x) * B x := by rw [inv]
      _ = _ := by rw [mul_assoc, ab, mul_one]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b,
    ← Matrix.trace_conjTranspose]
  let m := pos.isUnit.unit
  have eq : (↑m : Matrix _ _ ℂ) * B x = (A x)ᴴ * (↑m : Matrix _ _ ℂ) := intertwine
  change (B x).trace = ((A x)ᴴ).trace
  rw [← Matrix.trace_units_conj m (B x), eq, mul_assoc, Units.mul_inv, mul_one]

namespace TwistedGradedVec
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    {h : IsAssociatorCocycle ω} (X Y : Center (TwistedGradedVec ω h))
    (n : IsNormalizedAssociator ω) (u : IsUnitaryAssociator ω)

include n u in
/-- For a circle-valued associator the inverse character is `χ_X⁻ = conj χ_X`. -/
theorem inverseFluxCharacter_eq_star (a x : G) :
    inverseFluxCharacter X a x = star (fluxCharacter X a x) := by
  unfold inverseFluxCharacter fluxCharacter
  split
  · rename_i p
    let (a : G) : Module.Finite ℂ (X.1.obj.obj ⟨a⟩) := X.1.property.2 a
    let t : Subgroup.centralizer ({a} : Set G) :=
      ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr p.symm⟩
    refine ((conjugationAction X).centralizerAction n a).trace_symm ?_ t
    intro y z
    rw [centralizerMultiplier, doubleTheta, Units.val_div_eq_div_val, Units.val_mul,
      norm_div, norm_mul, u, u, u, one_mul, div_one]
  · exact (star_zero _).symm

include n u in
/-- The Hermitian character pairing computes `dim Hom_{Z(Vec_G^ω)}(X,Y)`.
Characters vanish on noncommuting pairs, so no filtering of the sum is needed. -/
theorem hom_finrank_eq_hermitian_sum :
    (Module.finrank ℂ (X ⟶ Y) : ℂ) =
      (∑ a, ∑ x, star (fluxCharacter X a x) * fluxCharacter Y a x) / Fintype.card G := by
  have e := congrArg star (hom_finrank_eq_character_sum X Y
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  simpa only [star_natCast, star_div₀, star_sum, star_mul', inverseFluxCharacter_eq_star Y n u,
    star_star] using e

end TwistedGradedVec
end CatLib
