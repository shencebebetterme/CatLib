/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:43:07 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Orthogonality
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-!
# Integral coordinates and the norm of a codegree quotient

For the rational row the product of the two conjugates of the codegree
quotient is a positive integer. The stronger nonnegative dimension
expansion will be used in the small-codegree cases. Compare S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §10, pp. 19–20.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit Frobenius.Tower.OrbitDegree
open IntrinsicSphericalization
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

theorem quotient_expansion (pu : IsPseudoUnitary C) (χ : R) :
    ∃ a b c : ℕ, (D : ℂ) =
      (a + (b : ℂ) * (o.w : ℂ) + (c : ℂ) * (o.z : ℂ)) * dualCodegree χ := by
  obtain ⟨X,h⟩ := pu.codegree_object χ
  obtain ⟨a,b,c,e⟩ := o.dimension_expansion X
  have nz : dualCodegree χ ≠ 0 := fun hz =>
    (dualCodegree_positive χ).ne' (congrArg Complex.re hz)
  refine ⟨a,b,c,?_⟩
  rw [e] at h
  push_cast at h
  exact ((eq_div_iff nz).mp h).symm

namespace Orbit
variable {o : InvolutionOrbit C} (q : Orbit o)

/-- All automorphisms either preserve or interchange the two codegrees. -/
theorem pair_dim (τ : G) :
    (τ (D : ℂ) = D ∧ τ (q.otherD : ℂ) = q.otherD) ∨
    (τ (D : ℂ) = q.otherD ∧ τ (q.otherD : ℂ) = D) := by
  have e (σ : G) : σ (D : ℂ) = D ∨ σ (D : ℂ) = q.otherD := by
    rcases q.pair σ with eq|eq
    · have v := congrArg dualCodegree eq
      rw [twist,dualCodegree_comp,fp_codegree] at v
      exact Or.inl v
    · have v := congrArg dualCodegree eq
      rw [twist,twist,dualCodegree_comp,fp_codegree,dualCodegree_comp,fp_codegree] at v
      exact Or.inr (v.trans q.cast_otherD.symm)
  have ne := τ.injective.ne (Complex.ofReal_injective.ne q.otherD_ne)
  rw [q.cast_otherD] at ne ⊢
  have a := e τ
  have b := e (τ * q.σ)
  rw [q.cast_otherD] at a b
  rw [AlgEquiv.mul_apply] at b
  grind only

theorem otherD_lt (pu : IsPseudoUnitary C) : q.otherD < D := by
  have a := (conjugate_simpleDimension_perron q.σ (o.label 3)).2
  have b := (conjugate_simpleDimension_perron q.σ (o.label 2)).2
  rw [simpleDimension_eq_fpDim_of_pseudoUnitary pu] at a b
  change ‖q.σ (o.w : ℂ)‖ ≤ o.w at a
  change ‖q.σ (o.z : ℂ)‖ ≤ o.z at b
  rw [← q.cast_otherW,Complex.norm_real,Real.norm_eq_abs] at a
  rw [← q.cast_otherZ,Complex.norm_real,Real.norm_eq_abs] at b
  apply lt_of_le_of_ne _ q.otherD_ne
  rw [o.total]
  change 2 + 2 * q.otherW ^ 2 + q.otherZ ^ 2 ≤ 2 + o.z ^ 2 + 2 * o.w ^ 2
  nlinarith [sq_le_sq' (abs_le.mp a).1 (abs_le.mp a).2,
    sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2]

theorem integral_quotient (pu : IsPseudoUnitary C) :
    ∃ a b c : ℕ, D = (a + (b : ℝ) * o.w + c * o.z) * (q.f : ℝ) := by
  obtain ⟨a,b,c,e⟩ := o.quotient_expansion pu q.χ
  rw [q.codegree] at e
  exact ⟨a,b,c,by exact_mod_cast e⟩

theorem norm_bound (pu : IsPseudoUnitary C) : (q.f : ℝ)^2 ≤ D * q.otherD := by
  have hi := pu.codegree_divides q.χ
  rw [q.codegree] at hi
  have hj : IsIntegral ℤ ((q.otherD : ℂ) / q.f) := by
    rw [q.cast_otherD,← map_natCast q.σ q.f,← map_div₀]
    exact hi.map q.σ.toRingHom.toIntAlgHom
  obtain ⟨N,hN⟩ := integer_of_fixed_complex (hi.mul hj) (fun τ => by
    simp only [map_mul,map_div₀,map_natCast]
    rcases q.pair_dim τ with h|h <;> rw [h.1,h.2]; ring)
  have norm : (N : ℝ) = (D / q.f) * (q.otherD / q.f) := by exact_mod_cast hN
  have pos := fusionGlobalFPDim_pos (C := C)
  have fp : 0 < (q.f : ℝ) := by exact_mod_cast q.f_pos
  have pn : (0 : ℤ) < N := by
    have v := q.otherD_pos
    have t : 0 < (N : ℝ) := norm.symm ▸ (by positivity : 0 < (D / q.f) * (q.otherD / q.f))
    exact_mod_cast t
  have le : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [norm,div_mul_div_comm,le_div_iff₀ (by positivity),one_mul,← sq] at le
  exact le

end Orbit
end CatLib.RankFive.InvolutionOrbit
