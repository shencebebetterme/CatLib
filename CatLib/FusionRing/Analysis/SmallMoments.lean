/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:47:26 +08:00
-/
module

public import CatLib.FusionRing.Analysis.MatrixMoments
public import CatLib.FusionRing.Analysis.TripleTest
public import CatLib.FusionRing.Codegree.Orthogonality

/-! # Unconditional inequalities in arities one and two

Example 4.2 of Etingof, Nikshych and Ostrik. The two-function
pairing already has the required positivity by Plancherel and the
primary Schur property. No categorification is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexOrder InnerProductSpace TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace FusionBialgebra
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)

theorem pair_nonneg (x y : A) :
    0 ≤ P.integral (P.squareFunction x * P.squareFunction y) := by
  rw [← star_star (P.squareFunction x),P.star_squareFunction,← P.plancherel]
  let w := P.fourier (star (P.fourier.symm x))
  simp only [squareFunction,LinearEquiv.apply_symm_apply,star_mul,star_star]
  have r := P.trace_positive.square_nonneg (w * star y)
  rw [star_mul,star_star,mul_assoc,P.trace_positive.1] at r
  simpa only [w,mul_assoc] using r

end FusionBialgebra

namespace BasedRingData
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A) (u : B.IsUnital)
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : A →+* Module.End ℂ V} {σ : A →+* Module.End ℂ W}
  (hρ : B.IsStarRepresentation ρ) (hσ : B.IsStarRepresentation σ)

include u

theorem row_pair_nonneg {f g : I → ℂ} (hf : B.PositiveRow f) (hg : B.PositiveRow g) :
    0 ≤ ∑ i, f i * g i := by
  let := B.integralStar
  let := complexStarModule (A := A)
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  apply le_of_le_of_eq ((B.fusionBialgebra u).pair_nonneg x y)
  change ∑ i, (B.fpDim (B.basis i) : ℂ) ^ 2 *
    ((B.fourier u).symm (star x * x) i * (B.fourier u).symm (star y * y) i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [fourier_symm_apply,fourier_symm_apply,hx,hy]
  have h := Complex.ofReal_ne_zero.mpr (B.weight_pos i u).ne'
  field_simp

include hρ

theorem unary_moment_nonneg (v : V) :
    0 ≤ ∑ i, (B.fpDim (B.basis i) : ℂ) * ⟪ρ (B.basis i) v,v⟫_ℂ := by
  let δ := Complex.ofRealHom.comp (B.fpDimRingHom u (B.isTransitive_of_unital u))
  exact B.row_pair_nonneg u (B.character_positiveRow u δ) (B.coefficient_positiveRow hρ v)

include hσ in
theorem binary_moment_nonneg (v : V) (w : W) :
    0 ≤ ∑ i, ⟪ρ (B.basis i) v,v⟫_ℂ * ⟪σ (B.basis i) w,w⟫_ℂ :=
  B.row_pair_nonneg u (B.coefficient_positiveRow hρ v) (B.coefficient_positiveRow hσ w)

omit u in
theorem binary_moment_zero
    (irr : ∀ U : Submodule ℂ V, (∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤)
    (irr' : ∀ U : Submodule ℂ W, (∀ i, ∀ w ∈ U, σ (B.basis i) w ∈ U) → U = ⊥ ∨ U = ⊤)
    (ne : ¬ ∃ e : V ≃ₗ[ℂ] W, ∀ i v, e (ρ (B.basis i) v) = σ (B.basis i) (e v))
    (v : V) (w : W) :
    ∑ i, ⟪ρ (B.basis i) v,v⟫_ℂ * star ⟪σ (B.basis i) w,w⟫_ℂ = 0 := by
  have e := Codegree.matrix_orthogonality_ne B σ ρ irr' irr ne w v (innerₛₗ ℂ w) (innerₛₗ ℂ v)
  change ∑ i, ⟪w,σ (B.basis i) w⟫_ℂ * ⟪v,ρ (B.basis (B.dual i)) v⟫_ℂ = 0 at e
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) e
  rw [Complex.star_def,inner_conj_symm,hρ,mul_comm]

omit u in
theorem binary_moment_norm [Nontrivial V]
    (irr : ∀ U : Submodule ℂ V, (∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤)
    (v w : V) :
    ∑ i, ⟪ρ (B.basis i) v,v⟫_ℂ * star ⟪ρ (B.basis i) w,w⟫_ℂ =
      Codegree.formalOver B ρ * (‖⟪v,w⟫_ℂ‖ ^ 2 : ℝ) := by
  have e := Codegree.matrix_orthogonality B ρ irr w v (innerₛₗ ℂ w) (innerₛₗ ℂ v)
  change ∑ i, ⟪w,ρ (B.basis i) w⟫_ℂ * ⟪v,ρ (B.basis (B.dual i)) v⟫_ℂ =
    _ * ⟪v,w⟫_ℂ * ⟪w,v⟫_ℂ at e
  rw [mul_assoc,← inner_conj_symm w v,Complex.mul_conj,Complex.normSq_eq_norm_sq] at e
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) e
  rw [Complex.star_def,inner_conj_symm,hρ,mul_comm]

end BasedRingData
end CatLib
